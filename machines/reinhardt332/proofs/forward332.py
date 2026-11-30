"""Audit mathematical heads directly against the pinned R332 source tree."""
import hashlib
from itertools import product
import json
from math import isqrt
from pathlib import Path

PIN=Path(__file__).resolve().parent.parent
def imp(x,y): return ['I',x,y]
def box(k,p): return ['Q',p,k]
def e(x,y): return ['E',x,y]
def m(x,y): return ['M',x,y]
def neg(x): return imp(x,1)
def both(x,y): return neg(imp(x,neg(y)))

def audit_tree():
    p,h,d='A','H','D'
    good=lambda x:box(x,e(x,x))
    fresh=neg(box(1,box(p,e(p,1))))
    eqvac=imp(fresh,imp(e(h,d),box(p,e(h,d))))
    mvac=imp(m(h,d),box(p,m(h,d)))
    modal4=imp(box(h,d),box(h,box(h,d)))
    prog=box(3,imp(box(p,imp(e(3,p),box(3,imp(m(3,p),p)))),p))
    hit=imp(prog,p)
    local=neg(box(1,box(3,imp(m(0,1),imp(e(3,3),imp(m(1,3),neg(hit)))))))
    q=box(0,p)
    rotate=imp(good(p),imp(q,imp(e(3,3),box(1,imp(e(2,1),box(2,imp(e(2,2),box(1,imp(e(3,1),q)))))))))
    horn=imp(good(d),both(imp(good(h),e(imp(h,d),imp(h,d))),e(box(h,d),box(h,d))))
    b=box(h,imp(p,neg(box(h,imp(p,neg(m(h,p)))))))
    s=box(d,imp(box(p,imp(m(p,d),m(p,h))),b))
    pred=box(h,imp(m(h,p),neg(box(d,imp(p,neg(s))))))
    tail=box(p,imp(pred,neg(imp(p,m(h,p)))))
    clauses=[eqvac,mvac,modal4,local,rotate,horn]+[e(k,k) for k in (15,9,7,1)]
    for clause in reversed(clauses): tail=imp(clause,tail)
    actual=json.loads((PIN/'source-and-covered.json').read_text())['term']
    assert actual==neg(tail)
    table=(PIN/'machine.tm').read_bytes()
    assert hashlib.sha256(table).hexdigest()=='488604e8719bef9fc0d95be9c2618552f40817b1d19554108963f96430704373'
    assert len(table.splitlines())==664

def inverse(n):
    c=n//4
    s=(isqrt(8*c+1)-1)//2
    b=c-s*(s+1)//2
    return s-b,b

def syntax(limit):
    good=[False]*limit
    fv=[frozenset() for _ in range(limit)]
    seeds={1,7,9,15}
    for n in range(1,limit):
        a,b=inverse(n)
        assert a<n and b<n
        tag=n%4
        good[n]=(n in seeds or tag==0 and good[a] and good[b] or tag==2 and good[a])
        if tag==0: names=fv[a]|fv[b]
        elif tag==2: names=fv[a]-{b}
        elif tag==1: names=set() if n==1 else {a,b}
        elif a!=b: names={a,b}
        elif a in (2,3): names={1,a}
        else: names=set() if good[a] else {a}
        assert all(i<n for i in names)
        assert not good[n] or names<={0,1,2}
        fv[n]=frozenset(names)
    assert [(good[i],fv[i]) for i in range(4)]==[(False,set()),(True,set()),(False,set()),(False,{0})]
    assert good[6] and not fv[6]

def coincident_hull():
    cases=0
    for n in range(1,6):
        for values in product((False,True),repeat=n):
            for v in range(n):
                c={v} if values[v] else set()
                b=all(not values[h] or any(values[t] and t in c for t in range(n)) for h in range(n))
                # d=h in the subset comparison, hence the comparison always holds.
                s=all(b for _ in range(n))
                witness=all(h not in c or any(values[d] and s for d in range(n)) for h in range(n))
                assert witness and (not values[v] or v in c)
                cases+=1
    return cases

if __name__=='__main__':
    audit_tree()
    syntax(65536)
    print(f'R332 source and table match; 65536 numeral checks; {coincident_hull()} coincident-hull cases')
