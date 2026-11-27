"""Checks for the live terminal-skeleton padding argument on ordinary theorem fixtures."""
from itertools import product
from pathlib import Path
import sys

ARCHIVE = Path(__file__).resolve().parent.parent / "consistency-calculus-20261119" / "q" / "astra62"
sys.path.insert(0, str(ARCHIVE))
from horn_translate import compile_rows, q
from skeleton import erase
from skeleton_qil import wire


def live_rows(rows):
    want = {len(rows) - 1}
    for i in reversed(range(len(rows))):
        if i in want:
            rule, _, ann = rows[i]
            want.update(ann if rule == 9 else ann[:1] if rule == 10 else ())
    kept = sorted(want)
    order = {old: new for new, old in enumerate(kept)}
    result = []
    for i in kept:
        rule, formula, ann = rows[i]
        if rule == 9:
            ann = [order[k] for k in ann]
        elif rule == 10:
            ann = [order[ann[0]], ann[1]]
        result.append((rule, formula, ann))
    return result


def guarded_family(original, bits):
    rows = []
    images = []
    I = q.Imp
    guard = q.EQ_AXIOMS[0]

    def add(rule, f, ann=()):
        rows.append((rule, f, list(ann)))
        return len(rows) - 1

    def mp(major, minor):
        _, first, goal = rows[major][1]
        assert first == rows[minor][1]
        return add(9, goal, [major, minor])

    def syllogism(f, g):
        u, v = rows[f][1][1:]
        w = rows[g][1][2]
        weaken = add(0, I(I(v, w), I(u, I(v, w))))
        first = mp(weaken, g)
        ax = add(1, I(I(u, I(v, w)), I(I(u, v), I(u, w))))
        return mp(mp(ax, first), f)

    for rule, formula, ann in original:
        if rule == 9:
            major, minor = ann
            premise = original[minor][1]
            ax = add(1, I(I(guard, I(premise, formula)), I(I(guard, premise), I(guard, formula))))
            out = mp(mp(ax, images[major]), images[minor])
        elif rule == 10:
            prior, label = ann
            lifted = q.All(label, rows[images[prior]][1])
            gen = add(10, lifted, [images[prior], label])
            dist = add(5, I(lifted, I(q.All(label, guard), formula)))
            major = mp(dist, gen)
            vac = add(6, I(guard, q.All(label, guard)))
            out = syllogism(vac, major)
        else:
            old = add(rule, formula, ann)
            weaken = add(0, I(formula, I(guard, formula)))
            out = mp(weaken, old)
        images.append(out)
    subgoal = images[-1]
    current = add(7, guard, [0])
    choices = [add(8, q.Q_AXIOMS[i], [i]) for i in [0, 1]]
    for bit in [0, 1, *bits]:
        selected = choices[bit]
        ax = add(0, I(guard, I(rows[selected][1], guard)))
        current = mp(mp(ax, current), selected)
    mp(subgoal, current)
    return live_rows(rows)


def decode_tail(skel, width):
    start = len(skel) - (3 * (width + 2) + 1)
    refs = [skel[start + 3 * i + 2][1][1] for i in range(width + 2)]
    assert refs[0] != refs[1]
    return tuple(refs[:2].index(k) for k in refs[2:])


def check():
    theorem = q.EQ_AXIOMS[0]
    original = [(7, theorem, [0]), (10, q.All(4, theorem), [0, 4]),
                (0, q.Imp(theorem, q.Imp(q.All(4, theorem), theorem)), []),
                (9, q.Imp(q.All(4, theorem), theorem), [2, 0]), (9, theorem, [3, 1])]
    q.check_fields(q.proof_fields(original), require_refutation=False)
    encodings = set()
    for bits in product(range(2), repeat=6):
        rows = guarded_family(original, bits)
        assert rows == live_rows(rows)
        assert all(f != q.F for _, f, _ in rows)
        q.check_fields(q.proof_fields(rows), require_refutation=False)
        skel = erase(compile_rows(rows))
        assert decode_tail(skel, len(bits)) == bits
        encodings.add(wire(skel))
    assert len(encodings) == 64
    print("64 distinct live ordinary theorem fixtures passed both exact checks and tail recovery")


if __name__ == "__main__":
    check()
