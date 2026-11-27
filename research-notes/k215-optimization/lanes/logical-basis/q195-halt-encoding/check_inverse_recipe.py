"""Bounded arithmetic diagnostics, not a proof or a Lean/kernel check."""
from math import isqrt
import json


def pair(a, b):
    return b*b+a if a < b else a*a+a+b


def unpair(n):
    s = isqrt(n)
    r = n-s*s
    return (r, s) if r < s else (s, r-s)


def head(v):
    return unpair(max(v-1, 0))[0]


def tail(v):
    return unpair(max(v-1, 0))[1]


def triple(v, i, x):
    return pair(v, pair(i, x))


def untriple(p):
    v, ix = unpair(p)
    i, x = unpair(ix)
    return v, i, x


def table(v):
    w = max(1, v.bit_length())
    a = [v]
    for _ in range(w):
        a.append(tail(a[-1]))
    return a


counts = {"vectors": 0, "lookup_recurrences": 0, "stage_members": 0}
for v in range(4096):
    a = table(v)
    w = len(a)-1
    assert a[-1] == 0
    assert v == 0 or 2*tail(v) <= v
    k = ((v+2)**4).bit_length()-1
    assert k >= 2*w and w*(w+1) <= k*k
    b = 1 << w
    code = sum(x*(b**j) for j, x in enumerate(a))
    assert code < 1 << (w*(w+1))
    for j in range(w+1):
        assert (code // b**j) % b == a[j]
        for i in (0, 1, w, w+1, 2*w+5):
            at = lambda j, i: head(a[min(w, j+i)])
            assert at(j, i+1) == at(min(j+1, w), i)
            counts["lookup_recurrences"] += 1
    counts["vectors"] += 1

# Exact finite approximants A_(s+1)={p<=s:Phi(A_s,p)}. This tests the
# successor orientation and Good invariant without constructing huge HFS U.
c = set()
for s in range(320):
    nxt = set()
    for p in range(s+1):
        v, i, x = untriple(p)
        if (i == 0 and x == head(v)) or (i > 0 and triple(tail(v), i-1, x) in c):
            nxt.add(p)
            a = table(v)
            assert x == head(a[min(i, len(a)-1)])
            counts["stage_members"] += 1
    c = nxt

print(json.dumps({"status": "pass", "kind": "bounded diagnostic only", **counts}, sort_keys=True))
