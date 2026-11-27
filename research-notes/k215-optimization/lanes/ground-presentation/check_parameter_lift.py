"""Finite check of the parameter-lifting term, not of full QRA representability."""
import json, random, time
from pathlib import Path
import qra_presentation as A

def edge(r,n,x,y): return bool((r>>(n*x+y))&1)
def comp(r,s,n):
    result=0; mask=(1<<n)-1
    for x in range(n):
        row=0
        for y in range(n):
            if edge(r,n,x,y): row|=(s>>(n*y))&mask
        result|=row<<(n*x)
    return result

def conv(r,n):
    return sum(1<<(n*y+x) for x in range(n) for y in range(n) if edge(r,n,x,y))

def seed(m,q,n):
    def req(x,c):
        return not any(edge(q,n,x,y) for y in range(n)) or any(edge(q,n,x,z) and edge(m,n,z,c) for z in range(n))
    def close(c):
        return all(not edge(m,n,y,c) or (any(edge(q,n,x,y) for x in range(n)) and
            all(not all(not edge(m,n,w,x) or edge(m,n,w,y) for w in range(n)) or req(x,c) for x in range(n))) for y in range(n))
    return all(any(close(c) and req(a,c) for c in range(n)) for a in range(n))

def check(n,m,r):
    N=n+n*n; full=(1<<(N*N))-1
    pair=lambda a,x:n+a*n+x
    matrix=lambda edges:sum(1<<(N*x+y) for x,y in edges)
    env={'identity':matrix((x,x) for x in range(N)),
         'p0':matrix((pair(a,x),a) for a in range(n) for x in range(n)),
         'p1':matrix((pair(a,x),x) for a in range(n) for x in range(n)),
         'm':matrix((x,y) for x in range(n) for y in range(n) if edge(m,n,x,y)),
         'r':matrix((pair(a,x),y) for a in range(n) for x in range(n) for y in range(n) if (r>>(a*n*n+x*n+y))&1)}
    memo={}
    def val(t):
        if t in memo: return memo[t]
        op=t[0]
        if op=='atom': v=env[t[1]]
        elif op=='plus': v=val(t[1])|val(t[2])
        elif op=='neg': v=full^val(t[1])
        elif op=='seq': v=comp(val(t[1]),val(t[2]),N)
        elif op=='conv': v=conv(val(t[1]),N)
        else: raise AssertionError(op)
        memo[t]=v
        return v
    want=all(seed(m,(r>>(a*n*n))&((1<<(n*n))-1),n) for a in range(n))
    got=val(A.k)==val(A.e)
    if got!=want: raise AssertionError(dict(n=n,m=m,r=r,got=got,want=want))

start=time.monotonic(); counts=[]
for n in (1,2):
    count=0
    for m in range(1<<(n*n)):
        for r in range(1<<(n*n*n)):
            check(n,m,r); count+=1
    counts.append(dict(domain=n,interpretations=count,exhaustive=True))
rng=random.Random(215196198)
for _ in range(1000): check(3,rng.randrange(1<<9),rng.randrange(1<<27))
counts.append(dict(domain=3,interpretations=1000,exhaustive=False,seed=215196198))
result={'status':'PASS_BOUNDED_ONLY','scope':'parameter-lifting identity, not QRA axioms or infinite representability','cases':counts,'seconds':time.monotonic()-start}
Path(__file__).with_name('parameter-lift-check.json').write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
print(json.dumps(result))
