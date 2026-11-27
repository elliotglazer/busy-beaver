import random,itertools,time
from collections import defaultdict
import rename as r
paths=r.sites
row_for={j:i for i in (1,2,4,3,5,6,7,9) for j in r.ranges[i]}
perm=list(itertools.permutations((3,4,5)))
nodes={};lookup={};canonical={}
def fresh(k):
    if k not in canonical:canonical[k]=len(canonical)
    return canonical[k]
def leaves(p=""):
    if p in nodes:
        i,k,x=nodes[p];rid=row_for.get(i)
        seq=tuple(fresh((k,v[x-3] if k in ("CI","CD") and 3<=x<=5 else x)) for v in perm) if rid else (fresh((k,x)),)*6
        return rid,seq
    a,x=leaves(p+"0");b,y=leaves(p+"1")
    if a==b and a!=-1:
        z=tuple(fresh(pair) for pair in zip(x,y));bags[a].append(z)
        return a,z
    special.append((p,a,x,b,y));return -1,(p,)*6
bags=defaultdict(list);special=[]
for i,(p,k,x) in enumerate(paths):nodes[p]=i,k,x
leaves()
rows=sorted(set(row_for.values()))
bits={i:[sum(1<<w for w in {z[j] for z in bags[i]}) for j in range(6)] for i in rows}
fixed=sum(1<<z[0] for z in set(bags[None]))
def score(key):
    u=fixed
    for i,j in zip(rows,key):u|=bits[i][j]
    return u.bit_count()
results=[];rng=random.Random(187)
base=(0,)*len(rows)
print("identity score",score(base))
for attempt in range(500):
    key=tuple(rng.randrange(6) for _ in rows) if attempt else base
    for _ in range(30):
        j=rng.randrange(len(rows))
        variants=[key[:j]+(v,)+key[j+1:] for v in range(6)]
        sc=min(map(score,variants))
        key=rng.choice([k for k in variants if score(k)==sc])
    results.append((score(key),sum(i!=0 for i in key),key))
for sc,n,k in sorted(set(results))[:20]:
    print(sc,n,"_".join(str(i)+"".join(map(str,perm[j])) for i,j in zip(rows,k) if j))
