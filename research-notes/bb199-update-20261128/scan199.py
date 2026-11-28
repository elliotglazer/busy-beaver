"""Classify single-column axioms by small ordinary irreflexive models."""
import itertools
import json
from pathlib import Path


def index(new, old, equal):
    return new + 2 * old + 4 * equal


def models(masks, size):
    # A bit at position m denotes the Boolean matrix with truth table m.
    contains = [
        sum(1 << m for m in masks if required & ~m == 0)
        for required in range(256)
    ]
    edges = [(i, j) for i in range(size) for j in range(size) if i != j]
    first = {}
    for graph in range(1 << len(edges)):
        columns = [0] * size
        for k, (point, column) in enumerate(edges):
            columns[column] |= ((graph >> k) & 1) << point
        possible = contains[0]
        for old, point in itertools.product(columns, range(size)):
            some_output = 0
            for new in columns:
                required = 0
                for t in range(size):
                    required |= 1 << index(new >> t & 1, old >> t & 1, int(t == point))
                some_output |= contains[required]
            possible &= some_output
            if not possible:
                break
        while possible:
            bit = possible & -possible
            first.setdefault(bit.bit_length() - 1, list(columns))
            possible ^= bit
    return first


def main():
    total = [m for m in range(256) if all(m & (3 << i) for i in (0, 2, 4, 6))]
    first = {}
    for size in range(1, 5):
        for m, columns in models(total, size).items():
            first.setdefault(m, columns)
    # Every column is a natural-number initial segment, M(t,x) iff t<x.
    # For insertion or deletion of a distinguished point linear order alone
    # may not suffice. Complement, copy, and existential slack differ here.
    survivors = [m for m in total if m not in first]
    def forms(m):
        return [ [z for z in (0,1) if m & (1 << index(z,a,e))]
                  for e in (0,1) for a in (0,1)]
    def adj(t, f):
        return sum(1 << index(f(a, e), a, e) for a, e in t)
    inputs = list(itertools.product(range(2), repeat=2))
    cadj = adj(inputs, lambda a,e: int(not a or e))
    direct = adj(inputs, lambda a,e: a|e)
    assert cadj in survivors and direct in survivors
    assert all(all(not (column >> i & 1) for i,column in enumerate(cols)) for cols in first.values())
    # Independently verify every emitted countermodel against the quantifiers.
    for m, cols in first.items():
        for old,y in itertools.product(cols, range(len(cols))):
            assert any(all(m & (1 << index(new>>t&1, old>>t&1, int(t==y)))
                           for t in range(len(cols))) for new in cols)
    result = dict(total=len(total), eliminated=len(first), cadj=cadj, direct=direct,
                  survivors={m:forms(m) for m in survivors}, models=first)
    Path(__file__).with_name("scan199.json").write_text(json.dumps(result, indent=2))
    print({k:v for k,v in result.items() if k != "models"})


if __name__ == "__main__":
    main()
