from pathlib import Path
from functools import lru_cache
from collections import defaultdict
import sys,json
HERE=Path(__file__).resolve().parent
LANES=HERE.parent
sys.path[:0]=[str(LANES/'formula-encoding/pa196-backend'),str(LANES/'integration')]
import baseline as e
import allocate_pa196 as a
G={(r['state'],e.s.subtree(e.tree,r['source_prefix'])):r for r in json.loads((LANES/'physical-folds/pa196-complete-entry-guards.json').read_text())['rows']}
groups,_=e.b.decoder_map(e.T,e.tree);O=defaultdict(set)
for q,ns in groups.items():
 for n in ns:O[n].add(q)
@lru_cache(None)
def good(n,p,q):
 if q not in O.get(n,()):return False
 r=G.get((q,n))
 if r and (not any(('1'+p).endswith(g)for g in r['required_suffix_any'])or('required_full_prefix_any'in r and p not in r['required_full_prefix_any'])):return False
 for bit,ch in enumerate(n):
  if e.s.leaf(ch):
   if not a.leaf_safe(q,bit,ch,p):return False
  else:
   z,_=a.edge(e.T,q,p,bit)
   if z is None or not good(ch,p+str(bit),z):return False
 return True

def examine(path):
 tree=e.s.tree(json.loads(path.read_text()));occ=defaultdict(list)
 for p,n in a.paths(tree):occ[n].append(p)
 fixed={};bad=[]
 for n,ps in occ.items():
  qs={q for q in O.get(n,()) if any(good(n,p,q)for p in ps)}
  if qs and all(any(good(n,p,q)for q in qs)for p in ps):fixed[n]=qs
  elif n in O:bad.append({'leaves':e.sp.size(n),'states':sorted(O[n]),'first_prefix':ps[0]})
 forced=[];changed=True
 while changed:
  changed=False
  for n in occ:
   if n in fixed:continue
   for bit,ch in enumerate(n):
    if e.s.leaf(ch)or ch not in fixed:continue
    if not any(all(good(ch,p+str(bit),q)for p in occ[n])for q in fixed[ch]):
     forced.append({'leaves':e.sp.size(ch),'states':sorted(fixed[ch])});del fixed[ch];changed=True
 used=set().union(*fixed.values())
 return {'source':path.name,'metrics':e.s.metrics(tree),'new_roles':len(occ)-len(fixed),'fixed_roles':len(fixed),'fixed_states':len(used),'incompatible_old':bad,'forced_universal':forced,'retained_1350':[e.sp.size(n)for n in fixed if 1350 in fixed[n]],'retained_1355':[e.sp.size(n)for n in fixed if 1355 in fixed[n]]}
if __name__=='__main__':
 sources=[HERE/'pa-two-rotation-2.json',HERE/'pa-round2-0-0.json',HERE/'pa-positive-rotation-0.json',HERE/'pa-positive-rotation-1.json']
 sources +=sorted(p for p in HERE.glob('pa-v*-rotation-*.json') if p.stem.split('-')[-1].isdigit())
 results=[examine(path)for path in sources];(HERE/'pa-retention-result.json').write_text(json.dumps(results,indent=2)+'\n')
 for r in results:print(json.dumps({k:r[k] for k in ['source','new_roles','fixed_roles','fixed_states','retained_1350','retained_1355','incompatible_old']}),flush=True)


