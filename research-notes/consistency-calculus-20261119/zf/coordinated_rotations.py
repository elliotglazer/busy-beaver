"""Bounded coordinated pure-decoder rotations; every changed factor is closed."""
from pathlib import Path
from collections import deque,Counter
import json,time
R=Path(__file__).resolve().parent
ns={'__file__':str(R/'source_rotations.py')};exec(compile((R/'source_rotations.py').read_text().split('parents=defaultdict(list)')[0],'rotation_setup','exec'),ns)
base,groups=ns['base'],ns['groups'];s=ns['s']
pure=sorted(q for q in groups if all(base[q,b][:2]==(b,1)for b in(0,1)))
ix={q:i for i,q in enumerate(pure)};sole={q for q in pure if len(groups[q])==1};closed=0
for q in sole:
 n=next(iter(groups[q]))
 for b in(0,1):
  if s.boundary(n[b])==(0,0,False):closed|=1<<(2*ix[q]+b)
fixed=Counter(t for(q,b),(w,d,t)in base.items()if q not in ix)
G=tuple(base[q,b][2]for q in pure for b in(0,1));queue=deque([(G,closed,())]);seen={(bytes(G),closed)};start=time.monotonic();tested=0;found=[];depthcounts=Counter()
while queue and time.monotonic()-start<105:
 g,cl,seq=queue.popleft();tested+=1;depthcounts[len(seq)]+=1
 # Exact duplicate rows permit physical sharing; source meaning is audited later.
 pairs={}
 for q in pure:
  i=2*ix[q];pair=g[i:i+2]
  if pair in pairs:
   p=pairs[pair]
   if seq:found.append({'rotations':seq,'merge':[q,p]});break
  else:pairs[pair]=q
 if found:break
 if len(seq)>=4:continue
 indeg=fixed.copy();indeg.update(g)
 for q in sole:
  i=2*ix[q]
  for side in(0,1):
   r=g[i+side]
   if r not in sole or indeg[r]!=1 or r==q:continue
   j=2*ix[r]
   if not all((cl>>k)&1 for k in(i+1-side,j,j+1)):continue
   h=list(g)
   if side==1:
    a,b,c=g[i],g[j],g[j+1];h[i]=r;h[i+1]=c;h[j]=a;h[j+1]=b
   else:
    a,b,c=g[j],g[j+1],g[i+1];h[i]=a;h[i+1]=r;h[j]=b;h[j+1]=c
   h=tuple(h);hc=cl|(3<<i)|(3<<j);key=bytes(h),hc
   if key in seen:continue
   seen.add(key);queue.append((h,hc,seq+((q,r,side),)))
report={'tested_graphs':tested,'seen_graphs':len(seen),'pending_graphs':len(queue),'depthcounts':dict(depthcounts),'seconds':time.monotonic()-start,'found':found}
(R/'coordinated-rotation-search.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report))
