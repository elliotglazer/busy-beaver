from pathlib import Path
from itertools import combinations, product
import json,sys
d=Path(__file__).resolve().parent
lines=(d/'candidate.tm').read_text().splitlines();st=lines[0].split()[-1]
T={(q,int(b)):(int(w),m,t) for q,b,w,m,t in (s.split() for s in lines[1:])}
S={q for q,b in T}
opts={e:[a] for e,a in T.items()}
for q,b,w,m,t in json.loads((d/'guarded-options.json').read_bytes()):opts[q,b].append((w,m,t))
def nm(s):return s.replace(':','_')
count=0
def emit(R,label):
 global count
 reach={st};queue=[st]
 for q in queue:
  for b in (0,1):
   t=R[q,b][2]
   if t!='halt' and t not in reach:reach.add(t);queue.append(t)
 if len(reach)>=len(S):return
 folder=d/('test-'+label);folder.mkdir(exist_ok=True)
 (folder/'candidate.tm').write_bytes(('#! start '+st+'\n'+''.join(f'{q} {b} {w} {m} {t}\n' for q in sorted(reach) for b in (0,1) for w,m,t in [R[q,b]])).encode());count+=1
for cut in sorted(S-{st,'d:0'}):
 live=S-{cut}
 while True:
  keep={q for q in live if all(any(a[2] in live or a[2]=='halt' for a in opts[q,b]) for b in (0,1))}
  if keep==live:break
  live=keep
 if st not in live or 'd:0' not in live:continue
 R={e:next(a for a in opts[e] if a[2] in live or a[2]=='halt') for e in T if e[0] in live}
 emit(R,'cut-'+nm(cut))
 changed=[(e,[a for a in opts[e] if a[2] in live or a[2]=='halt']) for e in R if T[e]!=R[e]]
 import math
 print(cut,len(live),len(changed),math.prod(len(v) for _,v in changed))
 folder=d/('test-cut-'+nm(cut));(folder/'allowed.json').write_text(json.dumps([[*e,v] for e,v in changed]))
def key(t,u):return tuple(sorted((t,u)))
pairs=set(combinations(sorted(S),2))
def ok(a,z):
 t=a[2];u=z[2]
 return a[:2]==z[:2] and (t==u or key(t,u) in pairs)
while True:
 pp={p for p in pairs if all(any(ok(a,z) for a,z in product(opts[p[0],b],opts[p[1],b])) for b in (0,1))}
 if pp==pairs:break
 pairs=pp
for p in sorted(pairs):
 # Enumerate local one-pair quotients with no need for additional merges.
 q,r=p
 if r in (st,'d:0'):q,r=r,q
 if q==st and r=='d:0' or q=='d:0' and r==st:continue
 def project(a):return a[:2]+(q if a[2]==r else a[2],)
 alternatives=[]
 for b in (0,1):
  aa=set(project(a) for a in opts[q,b])&set(project(a) for a in opts[r,b])
  alternatives.append(sorted(aa))
 for j,(a,b) in enumerate(product(*alternatives)):
  R={e:project(v) for e,v in T.items() if e[0]!=r};R[q,0]=a;R[q,1]=b
  emit(R,'merge-'+nm(q)+'-'+nm(r)+'-'+str(j))
report=dict(alternatives=sum(len(v)-1 for v in opts.values()),pairs=sorted(pairs),candidate_tables=count)
print(report);(d/'joint-report.json').write_text(json.dumps(report))


