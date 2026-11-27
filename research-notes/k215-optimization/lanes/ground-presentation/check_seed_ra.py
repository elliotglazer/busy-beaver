"""Bounded independent check of a relation-algebra form of the K seed axiom.
This checks finite interpretations only; the accompanying algebraic derivation
is the justification for the unbounded identity. No TM state count is implied.
"""
import json
import time
from pathlib import Path


def edge(r, n, x, y):
    return bool((r >> (x * n + y)) & 1)


def comp(r, s, n):
    mask = (1 << n) - 1
    ans = 0
    for x in range(n):
        row = 0
        for y in range(n):
            if edge(r, n, x, y):
                row |= (s >> (y * n)) & mask
        ans |= row << (x * n)
    return ans


def converse(r, n):
    return sum(1 << (y*n+x) for x in range(n) for y in range(n) if edge(r,n,x,y))


def original_seed(m, q, n):
    def request(x,c):
        return (not any(edge(q,n,x,y) for y in range(n)) or
                any(edge(q,n,x,z) and edge(m,n,z,c) for z in range(n)))
    def closure(c):
        for y in range(n):
            if not edge(m,n,y,c):
                continue
            if not any(edge(q,n,x,y) for x in range(n)):
                return False
            for x in range(n):
                if all(not edge(m,n,w,x) or edge(m,n,w,y) for w in range(n)):
                    if not request(x,c):
                        return False
        return True
    good = [c for c in range(n) if closure(c)]
    return all(any(request(a,c) for c in good) for a in range(n))


def algebraic_seed(m,q,n):
    top=(1 << (n*n))-1
    complement=lambda r: top ^ r
    subset=complement(comp(converse(m,n),complement(m),n))
    request=complement(comp(q,top,n)) | comp(q,m,n)
    bad=(m & complement(comp(converse(q,n),top,n))) | (comp(subset,m,n) & complement(request))
    good=complement(comp(top,bad,n))
    return comp(request & good,top,n)==top


started=time.monotonic()
counts=[]
for n in (1,2,3):
    bound=1 << (n*n)
    true=0
    for m in range(bound):
        for q in range(bound):
            direct=original_seed(m,q,n)
            algebraic=algebraic_seed(m,q,n)
            if direct != algebraic:
                raise AssertionError(dict(n=n,m=m,q=q,direct=direct,algebraic=algebraic))
            true+=direct
    counts.append(dict(domain=n,interpretations=bound*bound,satisfying=true))
result=dict(status='PASS_BOUNDED_ONLY',counts=counts,seconds=time.monotonic()-started,
            logical_equality_in_seed=False,unbounded_proof='see research/ground-presentation.txt',
            machine_generated=False,state_saving_measured=False)
Path(__file__).with_name('seed-ra-finite-check.json').write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
print(json.dumps(result))
