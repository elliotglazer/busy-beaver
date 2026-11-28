"""Finite-depth check only: nonextensional adjunction has multiple witnesses."""
import json
from pathlib import Path
from itertools import product

class Algebra:
    def __init__(self):
        self.table={}
        self.members=[]
    def object(self, members, tag):
        members=frozenset(members)
        key=members,tag
        if key not in self.table:
            self.table[key]=len(self.members)
            self.members.append(members)
        return self.table[key]
    def pair(self,x,y):
        return {self.object([self.object([x],i),self.object([x,y],j)],k)
                for i,j,k in product(range(2),repeat=3)}
    def decode(self,u):
        sets=[self.members[i] for i in self.members[u]]
        first,=frozenset.intersection(*sets)
        extras=frozenset.union(*sets)-{first}
        return first,next(iter(extras),first)

alg=Algebra()
a,b=[alg.object([],i) for i in range(2)]
# Intentionally equal extensions and distinct objects.
assert a!=b and alg.members[a]==alg.members[b]
for x,y in product([a,b],repeat=2):
    assert len(alg.pair(x,y))>1
    assert all(alg.decode(u)==(x,y) for u in alg.pair(x,y))
root=min(alg.pair(a,b))
levels=[{root}]
for _ in range(3):
    levels.append({u for x in levels[-1] for u in alg.pair(x,x)})
assert not any(levels[i]&levels[j] for i in range(4) for j in range(i))
# Generate synchronously from the seed, and verify the proposed quotient
# agrees with equal depth on the tested truncation.
sync={(root,root)}
for l in range(3):
    sync|={(u,v) for x,y in sync if x in levels[l] and y in levels[l]
                   for u in alg.pair(x,x) for v in alg.pair(y,y)}
assert sync=={(x,y) for layer in levels for x in layer for y in layer}
report=dict(levelSizes=list(map(len,levels)),synchronousPairs=len(sync),uniqueChild=False,coordinateRecovery=True)
Path(__file__).with_name("stress-receipt.json").write_text(json.dumps(report,indent=2)+"\n")
print(json.dumps(report))
