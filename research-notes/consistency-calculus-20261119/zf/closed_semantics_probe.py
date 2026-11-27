"""Bounded diagnostic of closed source roles. Sampling is not a proof."""
from pathlib import Path
from collections import defaultdict, Counter
import json, random, time
R=Path(__file__).resolve().parent
ns={'__file__':str(R/'source_rotations.py')}
exec(compile((R/'source_rotations.py').read_text().split('parents=defaultdict(list)')[0],'source_setup','exec'),ns)
s,groups,base=ns['s'],ns['groups'],ns['base']
roles={q:next(iter(v)) for q,v in groups.items() if len(v)==1 and s.boundary(next(iter(v)))==(0,0,False)}
rng=random.Random(206)
inputs=[(0,)*9]+[tuple(n if i==j else 0 for i in range(9)) for j in range(9) for n in (1,2,3)]+[tuple(rng.randrange(4)for _ in range(9)) for _ in range(20)]
def run(n,initial):
 rows=s.sites((n,('CH',None))); end=len(rows)-1; graph=s.graph_intervals(rows); regs=list(initial); pc=0
 for tick in range(20000):
  _,op,arg=rows[pc]; edges=graph[pc][1]
  if op=='CI':regs[arg]+=1;pc=edges[0]
  elif op=='CD':
   if regs[arg]==0:pc=edges[0]
   else:regs[arg]-=1;pc=edges[1]
  elif op in ('CB','CC'):pc=edges[0]
  else:raise ValueError(op)
  if pc==end:return tuple(regs),tick+1
 return None,tick+1
began=time.monotonic(); buckets=defaultdict(list); details=[]
for q,n in roles.items():
 outs=[];steps=0
 for initial in inputs:
  result,ticks=run(n,initial);steps=max(steps,ticks)
  if result is None:break
  outs.append(result)
 if len(outs)==len(inputs):buckets[tuple(outs)].append(q)
 details.append({'state':q,'leaves':len(s.sites(n)),'samples_passed':len(outs),'maximum_steps':steps})
matches=[qs for qs in buckets.values() if len(qs)>1]
result={'scope':'Finite input diagnostic only, no equivalence claimed','inputs':len(inputs),'roles':len(roles),'seconds':time.monotonic()-began,'matching_output_buckets':matches,'details':details}
(R/'closed-semantics-probe.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({k:v for k,v in result.items() if k!='details'}))
