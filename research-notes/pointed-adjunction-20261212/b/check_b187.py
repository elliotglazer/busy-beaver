"""Independent local checks of the interpreted incidence used at B187.

Use Python 3.10+ and Node, passing the Busy Beaver repository as optional argument.
Keep the paper proof separate. Finite diagnostics cannot prove bounded-induction soundness.
"""
from __future__ import annotations
from hashlib import sha256
from itertools import product
from math import isqrt
import json
from pathlib import Path
from subprocess import check_output
import sys

HERE = Path(__file__).resolve().parent
SOURCE = Path(sys.argv[1]).resolve() if len(sys.argv)>1 else HERE
ACTUAL = SOURCE/"research-notes/pointed-adjunction-20261128/machine-187.tm"
PIN = "58241af4b9ce93fb5c01c47ecd6df519cf1fbdb6efd9b4f5d0195213efb2785f"


def cons(u, v):
    return (u+v+1)**2 + v


def split(x):
    assert x >= 0
    a = isqrt(x)
    v = x - a*a
    if v >= a:
        return None
    return (a-1-v, v)


def read(x):
    ys = []
    remaining = x.bit_length()
    while remaining:
        p = split(x)
        if p is None:
            return ys
        u, v = p
        assert x == cons(u, v)
        assert u.bit_length() < x.bit_length() and v.bit_length() < x.bit_length()
        ys.append(v)
        x = u
        remaining -= 1
    assert x == 0
    return ys


def check_lists():
    n = 512
    for i in range(n):
        old = read(i)
        assert all(v < i for v in old)
        for j in range(n):
            new = read(cons(i, j))
            assert new == [j]+old
    deep = 0
    for i in range(10):
        deep = cons(deep, i%3)
    assert read(deep) == [i%3 for i in reversed(range(10))]
    return dict(pairs=n*n, deep_bits=deep.bit_length(), duplicate_points=True)


def check_gate():
    # Abstract booleans for the two open occurrences of phi and the
    # old membership relation. Equality of points enforces substitution.
    valid = 0
    for alias, same, uv, ut, fv, ft in product([False, True], repeat=6):
        if alias and (uv or ut):
            continue
        if same and (fv != ft or uv != ut):
            continue
        zv = uv or fv
        zt = ut or (fv and same)
        valid += 1
        assert not (ut and ft) or zt
        assert not zt or ut or ft
        assert not fv or zv
    return valid


def check_boot(raw):
    rows = {}
    for line in raw.decode("ascii").splitlines():
        q, sym, w, direction, dest = line.split()
        key = int(q), int(sym)
        assert key not in rows and w in {"0","1"} and direction in {"L","R"}
        assert 0<=int(dest)<=187
        rows[key] = int(w), 1 if direction=="R" else -1, int(dest)
    assert set(rows) == set(product(range(187), range(2)))
    assert [k for k,(_,_,n) in rows.items() if n==187] == [(154,0)]
    state = head = 0
    tape = set()
    for _ in range(44181):
        w, step, state = rows[state,int(head in tape)]
        if w:
            tape.add(head)
        else:
            tape.discard(head)
        head += step
        assert state < 187
    assert (state, head, len(tape)) == (148, -121, 186)
    return dict(states=187, rows=len(rows), halt_at=[154,0], steps=44181,
                state=state, head=head, ones=len(tape))


def check_historical_receipts():
    def run(path):
        return json.loads(check_output(["node",str(SOURCE/path)],cwd=SOURCE))
    registers = run("research-notes/bb191-independence-20261128/pa/191-register-check.cjs")
    assert registers == dict(sites=3966, macroOperations=274, stackHeads=9,
                             expressionNodes=85, negativeControls=5)
    reports = run("research-notes/pointed-adjunction-20261128/verify.cjs")
    actual, = [r for r in reports if r["workingStates"]==187]
    assert actual["sha256"] == PIN and not actual["errors"]
    assert actual["windowCases"]==7050 and actual["maxWindowSteps"]==142
    assert actual["contractedEdges"]==3964 and actual["engineRows"]==58
    assert actual["startupRegisters"] == [2]+[0]*8
    return registers, actual


def main():
    if not __debug__:
        raise RuntimeError("assertions required")
    raw = ACTUAL.read_bytes().replace(b"\r\n", b"\n")
    assert sha256(raw).hexdigest()==PIN
    for candidate in [HERE/"machine-187.tm", HERE/"B187.tm"]:
        if candidate.exists():
            assert candidate.read_bytes()==raw
    checks = dict(literal=check_boot(raw), lists=check_lists(), logical_cases=check_gate())
    checks["registers"], checks["source"] = check_historical_receipts()
    print(json.dumps(checks,indent=2,sort_keys=True))


if __name__=="__main__":
    main()
