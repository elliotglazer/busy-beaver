"""Finite regressions for the relation-algebra seed and the singleton tuple code."""
from itertools import combinations, product


def subsets(xs):
    seq = tuple(xs)
    return frozenset(frozenset(ys) for n in range(len(seq)+1) for ys in combinations(seq,n))


def test_identity(domain):
    whole = frozenset(product(domain, repeat=2))
    mem = frozenset((x,y) for x,y in whole if x in y)
    def gate(r,s,t):
        return whole - {(x,y) for x,y in t if any((z,x) in r and (z,y) in s for z in domain)}
    def neg(r):
        return gate(whole, whole, r)
    p, q = gate(mem, neg(mem), whole), gate(neg(mem), mem, whole)
    ident = neg(gate(q,p,q))
    assert ident == {(x,x) for x in domain}
    for r,s in product((p,q,ident,mem,neg(mem),whole,frozenset()),repeat=2):
        assert gate(ident,r,s) == whole-(r & s)


def test_tuples():
    zero = frozenset()
    level = subsets(subsets(zero))
    points = subsets(subsets(level))
    def tag(b, bit):
        c = frozenset(frozenset([x]) for x in b)
        return c | {zero} if bit else c
    def pair(x,y):
        return frozenset(tag(b,i) for i,v in enumerate((x,y)) for b in v)
    for x,y in product(points,repeat=2):
        z = pair(x,y)
        for i,v in enumerate((x,y)):
            assert frozenset(b for b in subsets(level) if tag(b,i) in z) == v
    return len(points)**2


if __name__ == "__main__":
    d = frozenset()
    for _ in range(4):
        d = subsets(d)
        test_identity(d)
    print("identity and NAND on four finite ranks; tuple projections on",test_tuples(),"ordered pairs")

