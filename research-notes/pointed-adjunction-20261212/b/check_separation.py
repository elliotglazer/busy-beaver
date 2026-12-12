"""Finite regression for the two unbounded separation arguments.
No proof assistants or external libraries required.
"""
import json
from math import isqrt
from pathlib import Path
import sys

def K(a,b):return (a+b)*(a+b+1)//2+b
def S(b):return K(0,b)
def proj(v):
    d=(isqrt(8*v+1)-1)//2
    b=v-d*(d+1)//2
    return d-b,b

def exhaustive(n):
    f=[];g=[]
    for v in range(n):
        a,b=proj(v)
        assert K(a,b)==v and 2*b<=v
        f.append(a);g.append(b)
    path=[0]*n
    slow=[0]*n
    old=[0]*n
    n0=n1=na=prefix=0
    maxpath=maxslow=nslow=0
    for v in range(n):
        a,b=f[v],g[v]
        r=g[g[b]]
        if a==0:
            n0+=1
            old[v]=-1+(old[b-1] if b else 0)
            nxt=[b]
        elif a==1:
            n1+=1
            old[v]=(old[g[b]-1] if g[b] else 0)
            nxt=[g[b]]
        else:
            na+=1
            old[v]=8+(old[r-1] if r else 0)
            c=a-2;full=S(c)+r
            assert b>=4*r and full<v and 2*g[full]<=v
            if c<r: assert 2*full<=v
            if 2*full>v:
                nslow+=1
                assert c>=r
                if r==0:
                    assert f[full]==0
                else:
                    assert K(c+2-r,r-1)==full and f[full]>=2
                    assert 4*g[g[g[full]]]<=r-1
                slow[v]=1+slow[full]
                assert slow[v]<=r.bit_length()+1
            nxt=[full,g[full]]
        prefix+=old[v]
        assert prefix>=-2*(v+1)
        assert prefix>=6*na-3*n0-2*n1
        if v+1>=64:assert prefix>=v+1
        if v>0:
            assert min(nxt)>=0 and max(nxt)<v
            path[v]=1+max(path[x] for x in nxt)
            m=v.bit_length()
            assert path[v]<=m+(m+1)**2
            maxpath=max(maxpath,path[v])
            maxslow=max(maxslow,slow[v])
    return dict(cursors_checked=n, longest_positive_path=maxpath,
                possible_slow_edges=nslow,longest_slow_run=maxslow,
                final_prefix_bound_for_187=prefix)

if __name__=="__main__":
    assert __debug__
    result=exhaustive(int(sys.argv[1]) if len(sys.argv)>1 else 1<<18)
    print(json.dumps(result,indent=2))
