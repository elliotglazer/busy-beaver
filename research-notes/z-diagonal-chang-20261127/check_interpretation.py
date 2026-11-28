"""Finite fixtures for the marked-set interpretation. No infinite set is simulated."""
from itertools import combinations, product
import json
from pathlib import Path


def subsets(s):
    return [frozenset(xs) for n in range(len(s) + 1) for xs in combinations(s, n)]


def powset(a):
    return frozenset(subsets(a))


def point(a, selected):
    assert all(x <= a for x in selected)
    return frozenset([a, *selected])


def admissible(a):
    return all(admissible(x) for x in a) and (not a or any(all(x <= m for x in a) for m in a))


def pair_at(r, x, y):
    assert x in r and y in r
    q = powset(r)
    return point(q, [point(r, [x]), point(r, [x, y])])


def unpair_at(r, p):
    # Decode the Kuratowski pair after removing each of its two levels of padding.
    rows = {row - {r} for row in p - {powset(r)}}
    left, = frozenset.intersection(*rows)
    others = frozenset.union(*rows) - {left}
    return (left, next(iter(others), left))


zero = frozenset()
one = frozenset([zero])
two = frozenset([zero, one])
w = frozenset([zero, one, two])
levels = [w, powset(w), powset(powset(w))]
base = set(w)


def encode(family):
    if family in base:
        return family
    for level in levels:
        if family <= level:
            return point(level, family)
    raise ValueError("family exceeds the fixture's levels")


def payload(c):
    if c in base:
        return c
    heads = [t for t in levels if t in c and (c - {t}) <= t]
    assert len(heads) == 1
    return c - {heads[0]}


def main():
    marker = frozenset([one, two])
    left, right = frozenset([one]), frozenset([two])
    b = point(marker, [left, right])
    assert admissible(b) and not admissible(b - {marker})
    # Both bounds encode the same source pairs with different byte-free set codes.
    for x, y in product(w, repeat=2):
        for r in levels[:2]:
            assert unpair_at(r, pair_at(r, x, y)) == (x, y)
        assert pair_at(w, x, y) != pair_at(levels[1], x, y)
    for r in levels[:2]:
        assert len({pair_at(r,x,y) for x,y in product(r, repeat=2)}) == len(r)**2
    # The finite analogue of the representation lemma, including natural-number collisions.
    first = {encode(f) for f in subsets(w)}
    items = sorted(first, key=lambda x: (len(x), repr(x)))
    families = subsets(frozenset(items))
    codes = {encode(f) for f in families}
    assert len(codes) == len(families)
    for f in families:
        a = encode(f)
        assert payload(a) == f
        assert all(encode(payload(child)) == child for child in payload(a))
        # Bounded fixture for the power-set representation and decoding.
        powers = frozenset(encode(sub) for sub in subsets(f))
        if powers <= levels[-1]:
            assert {payload(child) for child in payload(encode(powers))} == set(subsets(f))
    x = encode(frozenset([two]))
    extra = point(levels[2], payload(x))
    assert extra != x and payload(extra) == payload(x) and encode(payload(extra)) != extra
    print(json.dumps({"finite_seed_size": len(w), "pair_injection_checks": sum(len(r)**2 for r in levels[:2]),
                      "cross_bound_decodings": len(w)**2, "family_roundtrips": len(families),
                      "noncanonical_header_rejected": True, "literal_deletion_counterexample": True}))


if __name__ == "__main__":
    main()
