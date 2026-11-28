from pathlib import Path
import hashlib,json
from collections import deque
base=Path(__file__).resolve().parent
p=base.parent/'pra235/machine.tm'
raw=p.read_bytes()
assert hashlib.sha256(raw).hexdigest()=='1fe712d15d70f49bf078e287975408f1b7feb65e75ba33e97cec60ab13534b31'
T={}
for line in raw.decode().splitlines():
 q,b,v,d,t=line.split()
 row=(int(q),int(b))
 assert row not in T and d in ('L','R') and v in ('0','1')
 T[row]=(int(v),d,'HALT' if t=='235' else int(t))
assert set(T)=={(q,b) for q in range(235) for b in range(2)}
def search(k):
 mask=(1<<(2*k+1))-1
 todo=deque([(0,0)])
 seen=set(todo)
 live=set()
 while todo:
  q,w=todo.popleft()
  b=(w>>k)&1
  live.add((q,b))
  v,d,t=T[q,b]
  if not isinstance(t,int):continue
  w=(w&~(1<<k))|(v<<k)
  u=(w>>1) if d=='R' else (w<<1)&mask
  for z in (u,u|(1<<(2*k) if d=='R' else 1)):
   if (t,z) not in seen:
    seen.add((t,z));todo.append((t,z))
 return live,len(seen)
def compatible(a,b,live):
 parent=list(range(235)); members={i:[i] for i in parent}
 def root(x):
  while parent[x]!=x:x=parent[x]
  return x
 pending=[(a,b)]
 while pending:
  a,b=map(root,pending.pop())
  if a==b:continue
  for bit in (0,1):
   rows=[T[q,bit] for q in members[a]+members[b] if (q,bit) in live]
   for row in rows[1:]:
    z=rows[0]
    if z[:2]!=row[:2]:return
    x,y=z[2],row[2]
    if x!=y:
     if not(isinstance(x,int) and isinstance(y,int)):return
     pending.append((x,y))
  parent[b]=a;members[a]+=members.pop(b)
 return [root(i) for i in range(235)]
live,n=search(5)
solutions=[]
for a in range(235):
 for b in range(a):
  m=compatible(a,b,live)
  if m:solutions.append((len(set(m)),a,b,m))
report={'sha256':hashlib.sha256(raw).hexdigest(),'states':235,'rows':470,'radius':5,'abstract_configurations':n,'live_rows':len(live),'tested_pairs':27495,'compatible_pairs':len(solutions)}
if solutions:report['best']=min(solutions)
(base/'receipt.json').write_text(json.dumps(report,indent=2))
print({k:v for k,v in report.items() if k!='best'})
