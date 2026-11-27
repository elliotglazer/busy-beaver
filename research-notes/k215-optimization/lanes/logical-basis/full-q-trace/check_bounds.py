"""Small exact checks of the growth audit's arithmetic and nth construction.

No full proof search, machine compilation, huge witness integers, or file writes.
"""
import json
from math import isqrt


def pair(a, b):
    return b*b+a if a < b else a*a+a+b


def unpair(n):
    a = isqrt(n)
    b = n-a*a
    return (b, a) if b < a else (a, b-a)


def triple(a, b, c):
    return pair(a, pair(b, c))


def idx(v):
    return (0, 0) if v == 0 else unpair(v-1)


def nth(v, i):
    for _ in range(i):
        v = idx(v)[1]
    return idx(v)[0]


def phi(old, pr):
    v, rest = unpair(pr)
    i, x = unpair(rest)
    return x == idx(v)[0] if i == 0 else triple(idx(v)[1], i-1, x) in old


def cantor(a, b):
    return (a+b)*(a+b+1)//2+b


def command(command, tail):
    op, *args = command
    if op == 'shift':
        return cantor(0, tail)
    if op == 'mp':
        return cantor(1, cantor(args[0], tail))
    c, x, y = args
    return cantor(c+2, cantor(y, cantor(x, tail)))


pair_cases = 0
for a in range(33):
    for b in range(33):
        assert unpair(pair(a, b)) == (a, b)
        assert pair(a, b) <= (a+b+1)**2
        pair_cases += 1

nth_cases = 0
max_stage = 0
for v in range(6):
    for i in range(4):
        x = nth(v, i)
        chain = []
        tail = v
        for j in range(i+1):
            chain.append(triple(tail, i-j, x))
            tail = idx(tail)[1]
        stage = max(chain)+i+2
        old = set()
        for t in range(stage):
            old = {pr for pr in range(t+1) if phi(old, pr)}
            assert all(pr <= t for pr in old)
        assert triple(v, i, x) in old
        assert max(chain) <= (v+i+x+3)**4
        nth_cases += 1
        max_stage = max(max_stage, stage)

command_cases = 0
for a in range(9):
    for tail in range(25):
        for c in [('shift',), ('mp', a), ('ax', a, a, a)]:
            out = command(c, tail)+1
            assert out+a+8 <= (tail+a+8)**32
            command_cases += 1

vector_cases = 0
for m in range(9):
    v = 0
    for length in range(1, 8):
        before = v+m+3
        v = pair(m, v)+1
        assert v+m+3 <= before**3
        vector_cases += 1

print(json.dumps({
    'status': 'PASS_SMALL_ARITHMETIC_AND_NTH_CONSTRUCTION_CHECKS',
    'square_pair_cases': pair_cases,
    'nth_chain_cases': nth_cases,
    'max_fixpoint_stage': max_stage,
    'command_encoding_cases': command_cases,
    'vector_recurrence_cases': vector_cases,
    'scope': 'Arithmetic diagnostics only; no kernel theorem or native compiler bound.'
}, sort_keys=True))
