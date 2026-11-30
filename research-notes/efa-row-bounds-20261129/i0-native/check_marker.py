"""Test the interpreted membership on a transitive, nonordinal marker set."""
from itertools import permutations


def powerset(xs):
    items = list(xs)
    return frozenset(frozenset(x for i, x in enumerate(items) if mask & (1 << i))
                     for mask in range(1 << len(items)))


def main():
    zero = frozenset()
    one = frozenset({zero})
    two = frozenset({zero, one})
    nu = frozenset({zero, one, two})
    marker = frozenset({zero, one, frozenset({one})})
    assert marker != nu and all(x <= marker for x in marker)
    d = powerset(powerset(marker))
    reference = powerset(powerset(nu))
    assert marker in d and len(d) == len(reference) == 256
    checks = 0
    for order in permutations(marker):
        # Reconstruct the order using only membership in the given family.
        family = frozenset(frozenset(order[:i]) for i in range(len(order)))
        def before(s, t):
            return any(s in segment and t not in segment for segment in family)
        segment = {t: frozenset(s for s in marker if before(s, t)) for t in marker}
        image = dict(zip((zero, one, two), order))
        def H(obj):
            return frozenset(frozenset(image[t] for t in x) for x in obj)
        copies = {x: H(x) for x in reference}
        assert set(copies.values()) == d
        for b, bcopy in copies.items():
            interpreted_members = {
                frozenset(segment[t] for t in x) for x in bcopy
            }
            for a, acopy in copies.items():
                assert (acopy in interpreted_members) == (a in b)
                checks += 1
    print(checks, "interpreted membership comparisons passed")


if __name__ == "__main__":
    main()

