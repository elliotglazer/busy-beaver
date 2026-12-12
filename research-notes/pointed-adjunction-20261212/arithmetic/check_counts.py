"""Finite regression checks of the separation papers' recurrences."""
from math import isqrt
import json
def K(a,b):
    return (a+b)*(a+b+1)//2+b
def split(x):
    d=(isqrt(8*x+1)-1)//2
    b=x-d*(d+1)//2
    return d-b,b
def check187(n):
    f=[]
    counts=[0,0,0]
    F=0
    for s in range(n):
        a,b=split(s)
        assert K(a,b)==s
        j=min(2,a)
        counts[j]+=1
        u=b
        for _ in range(j):
            u=split(u)[1]
        assert u<=s
        f.append((-1,0,8)[j]+(f[u-1] if u>0 else 0))
        F+=f[-1]
        N=s+1
        i,k,x=counts
        assert F>=6*x-3*i-2*k and F>=-2*N
        if N>=4: assert x>0 and i<=x+2
        if N>=64: assert F>=N
        if N<5: assert F==(-1,-1,-3,5)[s]
    # Direct execution of each seventh formal candidate, independently of sums.
    for s in range(0,n,7):
        w=s
        df=0
        while True:
            a,u=split(w)
            if a==0:
                df-=1
            else:
                _,u=split(u)
                if a>1:
                    df+=8
                    _,u=split(u)
            if not u: break
            w=u-1
        assert df==f[s]
    return dict(seeds=n,stack_floor=F,first_tags=counts)
def check147(n):
    slowprefix=[0]
    longest=[0]
    for v in range(1,n+1):
        a,b=split(v)
        assert b*2<=v
        if a==0:
            nxt=[b]
        elif a==1:
            nxt=[split(b)[1]]
        else:
            c=a-2
            r=split(split(b)[1])[1]
            assert b>=4*r
            w=K(0,c)+r
            assert w<v
            miss=split(w)[1]
            assert 2*miss<=v
            nxt=[w,miss]
            if w*2>v:
                assert c>=r
                if r==0:assert split(w)[0]==0
                else:
                    assert split(w)==(c+2-r,r-1)
                    rr=split(split(r-1)[1])[1]
                    assert 4*rr<=r-1
        slowprefix.append(max([0]+[1+slowprefix[w] for w in nxt if 2*w>v]))
        longest.append(1+max(longest[w] for w in nxt))
        m=v.bit_length()
        assert slowprefix[-1]<=m+1 and longest[-1]<=m+(m+1)**2
    return dict(cursors=n,max_slow=max(slowprefix),max_path=max(longest))
if __name__=="__main__":
    if not __debug__: raise SystemExit("Run with assertions enabled")
    print(json.dumps(dict(old=check187(300000),new=check147(300000)),indent=2))
