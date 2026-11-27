"""Bounded checks of the unrestricted interface, including lost links and opaque proof reuse."""
from functools import lru_cache
from live_interface import EMPTY, RULES, bits, replay, search, step
from horn import obj, q
from object_phase import compare_erased

BY_NAME = {name:i for i,(name,_,_) in enumerate(RULES)}


class Builder:
    def __init__(self):
        self.state = EMPTY
        self.path = []
        self.objects = []
        self.facts = []
        self.fresh = 0
        self.peak = bits(EMPTY)
        self.slots = 0

    def issue(self, action):
        nxt = step(self.state, action)
        assert nxt is not None, action
        self.path.append(action)
        self.state = nxt
        self.peak = max(self.peak, bits(nxt))
        self.slots = max(self.slots, len(nxt[0]))
        self.fresh += 1
        return self.fresh

    def new(self, tag, *children):
        name = self.issue(("new", tag, *(self.objects.index(c) for c in children)))
        self.objects.append(name)
        return name

    def drop(self, name):
        i = self.objects.index(name)
        self.issue(("drop_obj", i))
        self.objects.pop(i)

    def derive(self, rule, args, refs):
        action = ("derive", BY_NAME[rule], tuple(self.objects.index(a) for a in args),
                  tuple(self.facts.index(r) for r in refs))
        name = self.issue(action)
        self.facts.append(name)
        return name


@lru_cache(None)
def rank(tree):
    kids = sorted((rank(c) for c in tree[1:]), reverse=True)
    if not kids:
        return 1
    return kids[0] + (len(kids) == 2 and kids[0] == kids[1])


def make_tree(b, tree):
    children = tree[1:]
    order = sorted(range(len(children)), key=lambda i:rank(children[i]), reverse=True)
    roots = [None] * len(children)
    for i in order:
        roots[i] = make_tree(b, children[i])
    root = b.new(tree[0], *roots)
    for child in roots:
        b.drop(child)
    return root


def alternating(k):
    sides = [q.Z, q.Z]
    for i in range(k):
        sides[i % 2] = q.Add(sides[i % 2], q.Var(i))
    formula = q.Eq(*sides)
    for i in reversed(range(k)):
        formula = q.Exists(i, formula) if i % 2 else q.All(i, formula)
    return formula


def checked_suffix(b, a):
    f = b.new("F")
    p = b.new("I", f, a)
    first = b.derive("EF", (p,), ())
    b.drop(a)
    goal = b.new("I", f, p)
    major = b.new("I", p, goal)
    second = b.derive("K", (major,), ())
    b.derive("MP", (goal,), (second, first))


def check():
    empty, visited = search(10)
    assert empty is None
    witness, discovered = search(15, lambda s:any(f[0] == "NF" for f in s[1]))
    assert witness is not None
    _, prefix, _ = replay(witness)
    assert prefix[-1][1][0] == "NF"
    print(f"all {visited} states at 10 bits give no False; auxiliary reachability path has {len(witness)} actions")

    b = Builder()
    f, o = b.new("F"), b.new("O")
    target = b.new("I", f, o)
    b.drop(o)
    b.new("Z")
    rejected = ("derive", BY_NAME["EF"], (b.objects.index(target),), ())
    assert step(b.state, rejected) is None

    suffixes = []
    for k in (8, 32, 64):
        b = Builder()
        a = alternating(k)
        root = make_tree(b, obj(a))
        core_peak = b.peak
        before = len(b.path)
        assert b.state == ((("Q", -1, -1),), ())
        checked_suffix(b, root)
        suffixes.append(b.path[before:])
        _, proof, end = replay(b.path)
        assert end == b.state and [RULES[r][0] for r, _, _ in proof] == ["EF", "K", "MP"]
        p = q.Imp(q.F, a)
        goal = q.Imp(q.F, p)
        rows = [(3,p,[]),(0,q.Imp(p,goal),[]),(9,goal,[1,0])]
        assert q.check_fields(q.proof_fields(rows),require_refutation=False)["rows"] == 3
        assert compare_erased(proof,False,1000000)[0] and not compare_erased(proof,True,1000000)[0]
        print(f"{k} alternating binders, {before} constructor/forget steps, {core_peak} peak construction bits, "
              f"{b.peak} peak proof bits, {b.slots} peak objects")
    assert suffixes[0] == suffixes[1] == suffixes[2]
    print("same suffix lifts from three different hidden trees; stale-edge rebinding rejected")


if __name__ == "__main__":
    check()
