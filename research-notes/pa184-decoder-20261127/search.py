from pathlib import Path
import hashlib,json
from collections import deque
root=Path(__file__).resolve().parent
source=root.parent/'../machines/pa184/pa184.tm'
data=source.read_bytes()
assert hashlib.sha256(data).hexdigest()=='8dde96bc9027696f2cbad65bdc39ac8212951c1e22ea555603c8afbd8067b197'
tbl={}
for line in data.decode().splitlines():
 q,s,w,d,t=line.split()
 tbl[int(q),int(s)]=(int(w),d,int(t))
def reachable(r):
 mask=(1<<(2*r+1))-1
 seen={(0,0)}
 todo=deque(seen)
 used=set()
 while todo:
  q,b=todo.popleft()
  s=(b>>r)&1
  used.add((q,s))
  w,d,t=tbl[q,s]
  if t==184: continue
  b=(b & ~(1<<r))|(w<<r)
  if d=='L': b=(b<<1)&mask; edge=1
  else: b>>=1; edge=1<<(2*r)
  for n in [(t,b),(t,b|edge)]:
   if n not in seen:
    seen.add(n)
    todo.append(n)
 return len(seen),used
best=None
stats=[]
for r in range(1,7):
 n,used=reachable(r)
 # unify compatible partial rows, retaining a witness from the original for each slot.
 groups={q:{s:tbl[q,s] for s in (0,1) if (q,s) in used} for q in range(184) if any((q,s) in used for s in (0,1))}
 rep={q:q for q in groups}
 changed=True
 while changed:
  changed=False
  for a in list(groups):
   if a not in groups: continue
   for b in list(groups):
    if b<=a: continue
    def project(edge):
     w,d,t=edge
     return w,d,a if t!=184 and rep[t]==b else rep.get(t,t)
    if all(project(groups[a][s])==project(groups[b][s]) for s in groups[a].keys() & groups[b].keys()):
     groups[a].update(groups.pop(b))
     for k in rep:
      if rep[k]==b:rep[k]=a
     changed=True
 order=sorted(groups)
 ids={q:i for i,q in enumerate(order)}
 H=len(ids)
 table={}
 for q in order:
  for s in (0,1):
   w,d,t=groups[q].get(s,(0,'R',184))
   table[ids[q],s]=w,d,ids[rep[t]] if t!=184 else H
 for q,s in used:
  w,d,t=tbl[q,s]
  assert table[ids[rep[q]],s]==(w,d,ids[rep[t]] if t!=184 else H)
 stats.append([r,n,len(used),H])
 if best is None or H<best:
  best=H
  rows=''.join(f'{q} {s} {w} {d} {t}\n' for (q,s),(w,d,t) in table.items()).encode()
  (root/'candidate.tm').write_bytes(rows)
  (root/'certificate.json').write_text(json.dumps(dict(radius=r,mapping={q:ids[rq] for q,rq in rep.items()},used=sorted(used),sha256=hashlib.sha256(rows).hexdigest()),indent=1))
print(stats)
(root/'search.json').write_text(json.dumps(stats))
