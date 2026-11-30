"""Check the witness-export skeleton on commuting nonreflexive modalities.

Each role consists of a value and a bit. Moving at that role must change the
bit, and can choose either represented value. E33 can depend arbitrarily on
both witness bits. Distinct-name conjugation recovers the same graph witnesses.
"""
from itertools import product
from random import Random

width=4
nodes=list(product(range(4),repeat=width))
def successors(s,i):
    for value in (0,1):
        v=list(s);v[i]=2*value+1-(s[i]&1);yield tuple(v)
def diamond(rows,i):
    return {s for s in nodes if any(t in rows for t in successors(s,i))}
def dia(rows,indices):
    for i in reversed(indices):rows=diamond(rows,i)
    return rows
def val(s,i):return s[i]//2
C={(x,y,a,b) for x,y,a,b in nodes if x//2==a//2 and y//2==b//2}
choices=Random(20)
tests=0;nonreflexive=False
for trial in range(96):
    # X and Y are slots 0,1 in this checker; A and B are slots 2,3.
    saw=choices.randrange(1<<16)
    graph={s for s in nodes if saw>>(4*s[0]+s[1])&1}
    pure=choices.randrange(1<<4)
    pxy={s for s in nodes if pure>>(2*val(s,0)+val(s,1))&1}
    pab={s for s in nodes if pure>>(2*val(s,2)+val(s,3))&1}
    start=dia(graph&pxy,[0,1])
    with_copies=dia(graph&pxy&C,[0,1,2,3]);assert start==with_copies
    reordered=dia(graph&pxy&C,[2,3,0,1]);assert with_copies==reordered
    final=dia(pab & dia(graph&C,[0,1]),[2,3]);assert reordered==final
    nonreflexive |= bool(graph-diamond(graph,0))
    tests+=len(nodes)
assert nonreflexive
print(tests,'assignments passed with nonreflexive witness-changing boxes')
