"""Check the specific PA1350 two-context fold against retained source footprints."""
from pathlib import Path
import sys,json
from collections import defaultdict
from functools import lru_cache
P=Path(__file__).parent;sys.path.insert(0,str(P.parent/'integration'))
import pa_context as e
import allocate_bounded as a
G={(r['state'],e.s.subtree(e.tree,r['source_prefix'])):r for r in json.loads((P/'pa196-complete-entry-guards.json').read_text())['rows']}
O=defaultdict(set)
for q,ns in e.groups.items():
 for n in ns:O[n].add(q)
@lru_cache(None)
def good(n,p,q):
 if q not in O[n]:return False
 r=G.get((q,n))
 if r and (not any(('1'+p).endswith(g)for g in r['required_suffix_any'])or('required_full_prefix_any'in r and p not in r['required_full_prefix_any'])):return False
 for bit,ch in enumerate(n):
  if e.s.leaf(ch):continue
  z,_=a.edge(e.T,q,p,bit)
  if z is None or not good(ch,p+str(bit),z):return False
 return True
@lru_cache(None)
def footprint(n,p,q):
 assert good(n,p,q)
 rows={(q,0),(q,1)};r=G.get((q,n))
 if r:rows.update(tuple(k)for k in r['protected_detour_rows'])
 for bit,ch in enumerate(n):
  if e.s.leaf(ch):continue
  z,tr=a.edge(e.T,q,p,bit);rows.update(tr);rows.update(footprint(ch,p+str(bit),z))
 return frozenset(rows)
source=P.parent/'emitter-sharing/pa-two-rotation-2.json';tree=e.s.tree(json.loads(source.read_text()));occ=defaultdict(list)
for p,n in a.paths(tree):occ[n].append(p)
protected=set();users=defaultdict(list)
for n,ps in occ.items():
 opts=[{q for q in O[n]if good(n,p,q)}for p in ps]
 if not all(opts):continue
 for p,qs in zip(ps,opts):
  for q in qs:
   ks=footprint(n,p,q);protected.update(ks)
   for k in [(1306,0),(1308,0)]:
    if k in ks:users[k].append({'source_prefix':p,'state':q,'leaves':e.s.metrics(n)['leaf_occurrences']})
for k in users:users[k].sort(key=lambda x:x['leaves'])
print('fixed_footprint_rows',len(protected),'users',dict(users))
result={'source':str(source),'patches':[[1306,0,0,1,61],[1308,0,0,1,1314]],'fixed_footprint_rows':len(protected),'conflicts':[{'row':k,'users':v}for k,v in users.items()]}
(P/'pa1350-fold-conflicts.json').write_text(json.dumps(result,indent=2)+'\n')
