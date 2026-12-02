"""Independent total decoder and executable tests for the arithmetic KP syntax."""
from functools import cache
from math import isqrt

def make(tag, l, r):
    return 2*(l+r)*(l+r+1)+4*r+tag

def pair_fields(code):
    k=code//4
    s=(isqrt(8*k+1)-1)//2
    r=k-s*(s+1)//2
    return s-r,r

def imp(l,r):return make(0,l,r)
def mem(l,r):return make(1,l,r)
def all_(v,f):return make(2,f,v)
def eq(l,r):return make(3,l,imp(1,r))
def bnd(a):return make(3,a,1)
def all_in(v,s,f):return all_(v,imp(mem(v,s),f))

def view(n):
    if n==0:return ("truth",)
    l,r=pair_fields(n)
    assert l<n and r<n
    if n%4==0:return ("imp",l,r)
    if n%4==1:return ("mem",l,r)
    if n%4==2:return ("all",r,l)
    if r==1:return ("aux",l)
    if r%4==0 and r>0:
        i,j=pair_fields(r)
        if i==1:return ("eq",l,j)
    return ("malformed",)

@cache
def bd(n):
    t=view(n)
    kind=t[0]
    if kind in ("truth","mem","eq"):return True
    if kind in ("aux","malformed"):return False
    if kind=="imp":return bd(t[1]) and bd(t[2])
    v,body=t[1:]
    t=view(body)
    if t[0]!="imp":return False
    guard=view(t[1])
    return guard[0]=="mem" and guard[1]==v and bd(t[2])

@cache
def decode(n):
    t=view(n)
    if t[0]=="aux":return ("truth",) if bd(t[1]) else ("falsum",)
    if t[0]=="malformed":return ("falsum",)
    if t[0]=="imp":return ("imp",decode(t[1]),decode(t[2]))
    if t[0]=="all":return ("all",t[1],decode(t[2]))
    return t

@cache
def labels(n):
    t=view(n)
    if t[0] in ("truth","aux","malformed"):return frozenset()
    if t[0] in ("eq","mem"):return frozenset(t[1:])
    if t[0]=="imp":return labels(t[1]) | labels(t[2])
    return frozenset([t[1]]) | labels(t[2])

if __name__=="__main__":
    from random import Random
    from collections import Counter
    rng=Random(572911)
    kinds=Counter()
    for n in range(100_000):
        t=view(n);kinds[t[0]]+=1
        decode(n);bd(n)
        assert all(x<n+5 for x in labels(n))
        if t[0]=="aux":assert not labels(n) and n==bnd(t[1])
        if t[0]=="eq":assert n==eq(*t[1:])
        if t[0]=="malformed":assert decode(n)==("falsum",) and not labels(n)
    assert decode(0)==("truth",) and decode(1)==("mem",0,0) and decode(3)==("falsum",)
    for _ in range(20_000):
        i,j,t=[rng.randrange(50_000) for k in range(3)]
        assert bd(mem(i,j)) and bd(eq(i,j))
        assert bd(imp(i,j))==(bd(i) and bd(j))
        assert bd(all_in(i,j,t))==bd(t)
        assert bd(all_in(i,i,t))==bd(t)
        assert decode(bnd(t))==( ("truth",) if bd(t) else ("falsum",))
        pad=imp(imp(mem(i,j),mem(i,j)),t)
        assert pad>i and pad>j and bd(pad)==bd(t)
    print("100000 raw codes; 20000 Horn, degenerate-bound and padding cases",dict(kinds))

