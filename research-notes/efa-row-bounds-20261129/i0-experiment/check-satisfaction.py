"""Compare the tuple and cylindrical readings of Chang's six node kinds."""
from itertools import product


def check(carrier, membership, width=3):
    assignments = list(product(carrier, repeat=width))
    tuples = [list(product(carrier, repeat=n)) for n in range(width + 1)]
    words = []
    counts = [0] * 6

    def add(arity, kind, left=0, right=0):
        # Ordinary finite tuples, with a witness appended at a binder.
        if kind <= 1:
            def test(a):
                x, y = a[left], a[right]
                return (x, y) in membership if kind == 0 else x == y
        elif kind == 2:
            def test(a):
                return False
        elif kind == 3:
            def test(a):
                return a not in words[left][1] or a in words[right][1]
        else:
            def test(a):
                return any(a + (x,) in words[left][1] and
                           (kind == 4 or (x, a[right]) in membership)
                           for x in carrier)
        truth = {a for a in tuples[arity] if test(a)}

        # Fixed-width assignments. Projection replaces coordinate arity.
        universe = set(assignments)
        if kind <= 1:
            relation = membership if kind == 0 else {(x, x) for x in carrier}
            cyl = {a for a in assignments if (a[left], a[right]) in relation}
        elif kind == 2:
            cyl = set()
        elif kind == 3:
            cyl = (universe - words[left][2]) | words[right][2]
        else:
            operand = words[left][2]
            if kind == 5:
                operand = {a for a in operand if (a[arity], a[right]) in membership}
            sections = {a[:arity] + a[arity + 1:] for a in operand}
            cyl = {a for a in assignments if a[:arity] + a[arity + 1:] in sections}
        assert cyl == {a for a in assignments if a[:arity] in truth}
        counts[kind] += 1
        words.append((arity, truth, cyl))
        return len(words) - 1

    pool = [[] for _ in tuples]
    for n in range(width, -1, -1):
        roots = [add(n, 2)]
        for i, j in product(range(n), repeat=2):
            roots.extend((add(n, 0, i, j), add(n, 1, i, j)))
        if n < width:
            for operand in pool[n+1]:
                roots.append(add(n, 4, operand))
                for j in range(n):
                    roots.append(add(n, 5, operand, j))
        # Deduplicate equivalent subformulas before forming both implications.
        reps = {frozenset(words[i][1]): i for i in roots}
        for i, j in product(reps.values(), repeat=2):
            roots.append(add(n, 3, i, j))
        pool[n] = list({frozenset(words[i][1]): i for i in roots}.values())
    return counts


if __name__ == "__main__":
    totals = [0] * 6
    # Enumerate every binary membership structure on two points.
    pairs = list(product(range(2), repeat=2))
    for mask in range(16):
        relation = {pair for i, pair in enumerate(pairs) if mask & (1 << i)}
        result = check((0, 1), relation)
        totals = [a + b for a, b in zip(totals, result)]
    assert all(totals)
    print("Checks by node kind (membership, equality, false, implication, "
          "existential, bounded existential):", totals)
    print("Total:", sum(totals))

