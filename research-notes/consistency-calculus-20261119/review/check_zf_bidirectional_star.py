"""Finite supplement to the two-star modal argument, independent of worker code."""
from itertools import product
from pathlib import Path
import hashlib, json

N=3
TOP=(1<<N)-1
edges=[(i,j) for i in range(N) for j in range(i,N)]
relations=[]
for mask in range(1<<len(edges)):
    rows=[0]*N
    for bit,(i,j) in enumerate(edges):
        if mask>>bit&1:
            rows[i]|=1<<j
            rows[j]|=1<<i
    relations.append(tuple(rows))
def diamond(r,p):
    return sum(1<<i for i in range(N) if r[i]&p)
def box(r,p):
    return sum(1<<i for i in range(N) if not r[i]&(TOP^p))
def le(p,q):
    return p&~q==0
def compose(r,s):
    rows=[]
    for i in range(N):
        out=0
        for j in range(N):
            if r[i]>>j&1:
                out|=s[j]
        rows.append(out)
    return tuple(rows)
adjunction=0
for r in relations:
    for p,q in product(range(TOP+1),repeat=2):
        assert le(diamond(r,p),q)==le(p,box(r,q))
        adjunction+=1
commuting=mixed=invariant=witness=0
for r,s in product(relations,repeat=2):
    if compose(r,s)!=compose(s,r):
        continue
    commuting+=1
    for p in range(TOP+1):
        assert le(diamond(r,box(s,p)),box(s,diamond(r,p)))
        mixed+=1
        if le(p,box(s,p)):
            assert le(diamond(r,p),box(s,diamond(r,p)))
            invariant+=1
    for x,y in product(range(TOP+1),repeat=2):
        if diamond(r,x)!=TOP or diamond(s,y)!=TOP or not le(x,box(s,x)):
            continue
        assert diamond(s,diamond(r,x&y))==TOP
        witness+=1
root=Path(__file__).resolve().parents[1]
paper=root/"zf/astra62/BIDIRECTIONAL-STAR.md"
data={
 "scope":"all symmetric relations on three worlds; supplement to the general algebraic paper proof",
 "worlds":N,"symmetric_relations":len(relations),
 "adjunction_cases":adjunction,"commuting_ordered_pairs":commuting,
 "mixed_modal_cases":mixed,"invariance_lifting_cases":invariant,
 "two_star_witness_cases":witness,
 "paper_sha256":hashlib.sha256(paper.read_bytes()).hexdigest(),
}
(root/"review/zf-bidirectional-star-independent.json").write_text(json.dumps(data,indent=2)+"\n",encoding="utf-8")
print(json.dumps(data,indent=2))

