"""Ordinary UI under unboundedly many alternating nonvacuous binders, with bounded live data."""
from interface_checks import Builder
from live_interface import replay
from object_chart_checks import find
from horn import obj, q


class Work(Builder):
    def trim(self, roots, judgments):
        for name in list(self.facts):
            if name not in judgments:
                i = self.facts.index(name)
                self.issue(("drop_fact", i))
                self.facts.pop(i)
        for name in list(self.objects):
            if name not in roots:
                self.drop(name)


def construct(k):
    if k < 1:
        raise ValueError("at least one binder")
    w = Work()
    x, zero, false = w.new("O"), w.new("Z"), w.new("F")
    keep = {x, zero, false}

    def positive_label(j):
        tags = []
        while j:
            tags.append("L" if j % 2 else "R")
            j = (j - 1) // 2
        assert tags
        a = x
        for i, tag in enumerate(reversed(tags)):
            child = a
            a = w.new(tag, child)
            if i + 1 < len(tags) and child != x:
                w.drop(child)
        ne = w.derive("neq-O" + tags[0], (x, a), ())
        return a, ne

    total = zero
    nt_zero = w.derive("nt-Z", (x, zero), ())
    nt = nt_zero
    for j in range(1, k+1):
        y, ne = positive_label(j)
        v = w.new("V", y)
        nv = w.derive("nt-V", (x, v), (ne,))
        total2 = w.new("A", total, v)
        nt2 = w.derive("nt-A", (x, total2), (nt, nv))
        total, nt = total2, nt2
        w.trim(keep | {total}, {nt, nt_zero})

    vx = w.new("V", x)
    hit = w.derive("st-hit", (x, zero, vx, zero), ())
    vac_sum = w.derive("st-vac", (x, zero, total, total), (nt,))
    vac_z = w.derive("st-vac", (x, zero, zero, zero), (nt_zero,))
    left, right = w.new("A", vx, total), w.new("A", zero, total)
    plus = w.derive("st-A", (x, zero, left, right), (hit, vac_sum))
    src, dst = w.new("E", left, zero), w.new("E", right, zero)
    sf = w.derive("sf-E", (x, zero, src, dst), (plus, vac_z))
    w.trim(keep | {src, dst}, {sf})
    nf_f = w.derive("nf-F", (x, false), ())
    sf_f = w.derive("sf-vac", (x, zero, false, false), (nf_f,))
    w.trim(keep | {src, dst}, {sf, sf_f})

    def wrap_not(src, dst, sf):
        s, d = w.new("I", src, false), w.new("I", dst, false)
        p = w.derive("sf-I", (x, zero, s, d), (sf, sf_f))
        w.trim(keep | {s, d}, {p, sf_f})
        return s, d, p

    for j in reversed(range(1, k + 1)):
        exist = j % 2 == 0
        if exist:
            src, dst, sf = wrap_not(src, dst, sf)
        y, ne = positive_label(j)
        nt_y = w.derive("nt-Z", (y, zero), ())
        s, d = w.new("Q", y, src), w.new("Q", y, dst)
        p = w.derive("sf-Q", (x, zero, s, d), (ne, nt_y, sf))
        src, dst, sf = s, d, p
        w.trim(keep | {src, dst}, {sf, sf_f})
        if exist:
            src, dst, sf = wrap_not(src, dst, sf)
    quant = w.new("Q", x, src)
    end = w.new("I", quant, dst)
    w.derive("UI", (end,), (sf,))
    return w


def expected(k):
    total = q.Z
    for j in range(1, k + 1):
        total = q.Add(total, q.Var(j))
    a, d = (q.Eq(q.Add(v, total), q.Z) for v in (q.Var(0), q.Z))
    for j in reversed(range(1, k + 1)):
        bind = q.All if j % 2 else q.Exists
        a, d = bind(j, a), bind(j, d)
    return q.Imp(q.All(0, a), d)


def main():
    from live_interface import RULES
    for k in (1, 4, 16, 64):
        w = construct(k)
        domain, proof, _ = replay(w.path)
        head = expected(k)
        assert proof[-1][1] == ("Th", find(domain, obj(head)))
        assert sum(RULES[rid][0] == "sf-Q" for rid, _, _ in proof) == k
        assert q.check_fields(q.proof_fields([(4, head, [1, 1])]), require_refutation=False)["rows"] == 1
        print(f"{k} active binders, {len(proof)} Horn rows, {len(w.path)} actions, "
              f"{w.peak} interface bits, at most {w.slots} live objects")


if __name__ == "__main__":
    main()
