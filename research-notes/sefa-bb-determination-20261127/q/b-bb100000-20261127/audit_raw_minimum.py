"""Compute the largest transition-preserving quotient reachable in the old table."""
from collections import defaultdict, deque
from pathlib import Path
import hashlib,json
root=Path(__file__).resolve().parent
f=root.parent/'q105611-b-sh-20261127'/'q218-baseline-20261127'/'q_ordinary_search.actions.json'
a=json.loads(f.read_bytes());n=len(a)//2
assert hashlib.sha256(f.read_bytes()).hexdigest()=='b344ba2e3a7cb886e2373dd83ea0143434106b51a8a498563cf82cc8bddd94d2'
reachable={0};todo=deque([0]);groups=defaultdict(set)
while todo:
    s=todo.popleft()
    if s==n:continue
    for e in a[2*s:2*s+2]:
        dest=e//4
        if dest not in reachable: reachable.add(dest);todo.append(dest)
for s in reachable:
    groups[(-1,) if s==n else (a[2*s]%4,a[2*s+1]%4)].add(s)
parts=list(groups.values());cl=[-1]*(n+1)
for i,p in enumerate(parts):
    for s in p:cl[s]=i
pred=[[[] for s in range(n+1)] for _ in range(2)]
for s in reachable:
    for b in range(2):
        dest=n if s==n else a[2*s+b]//4
        pred[b][dest].append(s)
work=deque((i,b) for i in range(len(parts)) for b in range(2))
while work:
    j,b=work.popleft()
    X=defaultdict(set)
    for dest in parts[j]:
        for s in pred[b][dest]:X[cl[s]].add(s)
    for i,sub in X.items():
        y=parts[i]
        if len(sub)==len(y):continue
        if len(sub)>len(y)//2:sub=y-sub
        y.difference_update(sub);k=len(parts);parts.append(sub)
        for s in sub:cl[s]=k
        # The existing large half remains scheduled iff formerly scheduled.
        # For a formerly unscheduled splitter its small new half suffices.
        for c in range(2):work.append((k,c))
for p in parts:
    if n in p:
        assert len(p)==1;continue
    assert len({(a[2*s]%4,cl[a[2*s]//4],a[2*s+1]%4,cl[a[2*s+1]//4]) for s in p})==1
print(json.dumps(dict(raw=n,reachable=len(reachable)-1,coarsest=len(parts)-1,removed=n-len(parts)+1)))
