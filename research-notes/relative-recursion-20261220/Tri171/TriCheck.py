"""Finite checks for Tri.md. Python 3.10+ and the standard library suffice."""
from random import Random
from itertools import product

def tables(k,depth=9,axis=None):
    """Compute H, D with cap k. If specified, axis(n,a,b,k) picks arbitrary G boundaries."""
    H=[]; D=[]
    for n in range(depth+1):
        h=[[0]*(k+1) for _ in range(k+1)]
        d=[[0]*(k+1) for _ in range(k+1)]
        for a,b in product(range(k+1),repeat=2):
            if n==0:h[a][b]=min(k,a+b)
            elif a*b==0:h[a][b]=0 if axis is None else axis(n,a,b,k)
            else:
                t=h[a][b-1]
                u=h[a-1][t]
                h[a][b]=H[n-1][b][min(k,u+2)]
                if axis is None and min(a,b)==1:assert h[a][b]==H[n-1][b][2]
            if a*b:
                u=d[a][b-1]
                v=max(u,d[a-1][u])
                x=min(k,v+1)
                d[a][b]=min(k,v+2) if n==0 else D[n-1][x][x]
        H.append(h);D.append(d)
    return H,D

def check():
    assert __debug__
    rand=Random(10203849)
    base=2;N=8
    old=None;count=0
    for k in range(base,58):
        H,D=tables(k,N)
        G,_=tables(k,N,lambda *args:rand.randrange(k+1))
        L=lambda x:min(k,2*x+2)
        for n,a,b in product(range(N),range(k+1),range(k+1)):
            h=H[n+1][a][b];d=D[n][a][b]
            count+=1
            assert h<=G[n+1][a][b]
            assert d<=D[n+1][a][b]
            assert H[n+1][min(k,a+1)][L(b)]>=L(d),(k,n,a,b,'first')
            assert D[n][L(a)][L(b)]>=L(h),(k,n,a,b,'second')
            if a*b:
                assert h>=min(k,b+2)
                assert d>=min(k,2*b)
                assert h>=max(H[n+1][a-1][b],H[n+1][a][b-1])
                assert d>=max(D[n][a-1][b],D[n][a][b-1])
                if b>=2:
                    assert G[n+1][a][b]>=min(k,a+b)
                    assert d>=min(k,2*a+2)
                    if a>=2:
                        assert d>=min(k,D[n][a-1][b]+2*b-2)
            if a>=3 and b==2:
                assert h>=H[n+1][a-2][min(k,a+1)]
            if old and max(a,b)<k:
                assert old[0][n+1][a][b]==min(k-1,h)
                assert old[1][n][a][b]==min(k-1,d)
        old=H,D
    print("Finite comparisons passed:",count,"tuples; caps",base,"through",k,"and",N,"stages")
if __name__=="__main__":check()
