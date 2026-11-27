"""Bounded walk through closed decoder rotations, allowing existing-pair reuse.
Search output is unaccepted until source reconstruction and whole runtime pass.
"""
from pathlib import Path
from collections import Counter
import json, random, time
R=Path(__file__).resolve().parent
ns={'__file__':str(R/'source_rotations.py')}
exec(compile((R/'source_rotations.py').read_text().split('parents=defaultdict(list)')[0],'rotation_setup','exec'),ns)
base,groups,s=ns['base'],ns['groups'],ns['s']
pure=sorted(q for q in groups if all(base[q,b][:2]==(b,1)for b in(0,1)))
ix={q:i for i,q in enumerate(pure)};sole={q for q in pure if len(groups[q])==1}
closed=0
for q in sole:
 n=next(iter(groups[q]))
 for b in(0,1):
  if s.boundary(n[b])==(0,0,False):closed|=1<<(2*ix[q]+b)
fixed=Counter(t for(q,b),(w,d,t)in base.items()if q not in ix)
G=tuple(base[q,b][2]for q in pure for b in(0,1))
rng=random.Random(206207);began=time.monotonic();tested=0;found=[];counts=Counter();maximum_depth=0
seen=set();restarts=0
while time.monotonic()-began<100 and not found:
 g=G;cl=closed;seq=[];restarts+=1;local_seen={(bytes(g),cl)}
 for depth in range(64):
  tested+=1; maximum_depth=max(maximum_depth,depth)
  pairs={}; duplicates=[]
  for q in pure:
   i=2*ix[q];pair=g[i:i+2]
   if pair in pairs:duplicates.append((q,pairs[pair]))
   else:pairs[pair]=q
  if duplicates and seq:
   found.append({'sequence':seq,'merges':duplicates,'graph':g});break
  if seq and seq[-1][0]=='reuse':
   reachable=set();agenda=[0]
   while agenda:
    z=agenda.pop()
    if z==209 or z in reachable:continue
    reachable.add(z)
    agenda.extend(g[2*ix[z]:2*ix[z]+2]if z in ix else(base[z,0][2],base[z,1][2]))
   if len(reachable)<207:
    found.append({'sequence':seq,'merges':[],'graph':g,'reachable_states':len(reachable)});break
  indeg=fixed.copy();indeg.update(g);moves=[]
  for q in sole:
   i=2*ix[q]
   for side in(0,1):
    r=g[i+side]
    if r not in sole or r==q:continue
    j=2*ix[r]
    if not all((cl>>k)&1 for k in(i+1-side,j,j+1)):continue
    if side==1:a,b,c=g[i],g[j],g[j+1];targetpair=(a,b)
    else:a,b,c=g[j],g[j+1],g[i+1];targetpair=(b,c)
    # Retarget q to a pre-existing pair without modifying shared child r.
    p=pairs.get(targetpair)
    if p is not None and p not in(q,r) and p in sole:
     h=list(g);h[i:i+2]=(p,c)if side==1 else(a,p);h=tuple(h)
     hc=cl|(3<<i);key=(bytes(h),hc)
     if key not in local_seen:moves.append((h,hc,('reuse',q,r,side,p),key))
    # Destructively rotate a child with one physical incoming transition.
    if indeg[r]==1:
     h=list(g)
     if side==1:h[i:i+2]=(r,c);h[j:j+2]=(a,b)
     else:h[i:i+2]=(a,r);h[j:j+2]=(b,c)
     h=tuple(h);hc=cl|(3<<i)|(3<<j);key=(bytes(h),hc)
     if key not in local_seen:moves.append((h,hc,('rotate',q,r,side),key))
  if not moves:break
  # Existing-pair reuse can free a state; prioritize it once present.
  priority=[m for m in moves if m[2][0]=='reuse']
  novel=[m for m in(priority or moves)if m[3]not in seen]
  g,cl,move,key=rng.choice(novel or priority or moves);seen.add(key);local_seen.add(key);seq.append(move);counts[move[0]]+=1
  if time.monotonic()-began>=100:break
report={'scope':'Synthesis only; source and whole runtime validation required','tested_graphs':tested,'distinct_graphs':len(seen),'restarts':restarts,'maximum_depth':maximum_depth,'moves':dict(counts),'seconds':time.monotonic()-began,'found':found,'pure_order':pure}
(R/'coordinated-rotation-walk.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({k:v for k,v in report.items()if k not in('pure_order','found')}));print(json.dumps({'found':found}))
