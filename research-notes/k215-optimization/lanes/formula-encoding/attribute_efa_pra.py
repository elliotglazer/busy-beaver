"""One source-node ownership pass for EFA311 and PRA257."""
from pathlib import Path
import sys,json,hashlib,importlib.util
from collections import defaultdict,Counter
from functools import lru_cache
sys.dont_write_bytecode=True
H=Path(__file__).resolve().parent;L=H.parent
sys.path.insert(0,str(H/'pa196-backend'));import baseline as e
s=e.s

def module(name,path):
 spec=importlib.util.spec_from_file_location(name,path);m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m);return m

def analyze(name,p,builder):
 raw=p.read_bytes();tree=s.tree(json.loads(raw));rows=s.sites(tree)
 regions=[('prefix',0,443)];at=443
 for i,item in enumerate(builder.axioms):
  f=item if name=='EFA311'else item[1]
  n=sum(len(e.flat(builder.mac[t]))for t in builder.tokens(f))
  regions.append((f'row{i}',at,at+n));at+=n
 regions.append(('tail',at,len(rows)))
 assert at==3658+len(rows)-len(e.rows)
 @lru_cache(None)
 def size(q):return 1 if s.leaf(q)else size(q[0])+size(q[1])
 owners=defaultdict(set);occurrence_owners=defaultdict(set);spans=defaultdict(list)
 def walk(q,lo):
  hi=lo+size(q);touch=tuple(label for label,a,b in regions if lo<b and a<hi)
  owners[q].update(touch);occurrence_owners[q].add(touch[0]if len(touch)==1 else 'boundary');spans[q].append((lo,hi,touch))
  if not s.leaf(q):walk(q[0],lo);walk(q[1],lo+size(q[0]))
 walk(tree,0)
 exclusive=Counter(next(iter(v))for q,v in owners.items()if len(v)==1)
 shared=Counter(len(v)for q,v in occurrence_owners.items()if len(v)>1)
 repeated=Counter(len(spans[q])for q in spans if len(spans[q])>1)
 boundary_only=sum(v=={'boundary'}for v in occurrence_owners.values())
 boundary=[q for q in owners if any(len(t)>1 for a,b,t in spans[q])]
 emitter_boundary=[q for q in boundary if all(443<=a and b<=at for a,b,t in spans[q])]
 internal=[]
 for q in emitter_boundary:
  if s.leaf(q):continue
  locations=spans[q];touch=sorted(set(x for _,_,ts in locations for x in ts));internal.append({'length':size(q),'occurrences':len(locations),'regions':touch,'first':locations[0][:2],'hash':hashlib.sha256(repr(q).encode()).hexdigest()})
 internal.sort(key=lambda x:(len(x['regions']),-x['length']))
 windows=[]
 for i in range(len(builder.axioms)-1):
  lo=regions[i+1][1];hi=regions[i+2][2]
  contained=[q for q,ps in spans.items()if any(lo<=a and b<=hi for a,b,t in ps)]
  unique=[q for q in contained if all(lo<=a and b<=hi for a,b,t in spans[q])]
  crossing=[q for q in unique if any(a<regions[i+1][2]<b for a,b,t in spans[q])]
  windows.append({'rows':[i,i+1],'span':[lo,hi],'exclusive_nodes':len(unique),'exclusive_cross_boundary':len(crossing)})
 return{'name':name,'source':str(p),'sha256':hashlib.sha256(raw).hexdigest(),'metrics':s.metrics(tree),'regions':regions,'exclusive_nodes_per_region':dict(exclusive),'shared_nodes_by_region_count':dict(shared),'total_nodes_shared_across_regions':sum(shared.values()),'boundary_only_nodes':boundary_only,'reused_DAG_nodes':sum(repeated.values()),'boundary_nodes_total':len(boundary),'emitter_boundary_nodes':len(emitter_boundary),'adjacent_windows':windows,'small_boundary_subtrees':internal[:24]}

b=module('efa_pa',L/'efa-runtime/efa_pa_driver.py');a=analyze('EFA311',L/'efa-runtime/efa-native-pa-safe.sites.json',b)
b=module('pra_pa',L/'pra-runtime/pra_pa_driver.py');c=analyze('PRA257',L/'pra-runtime/pra-native-pa.sites.json',b)
out={'scope':'Single exact source-DAG ownership census; no theorem changes or literal allocation. Regions identify source occurrences, not independent additive state costs.','results':[a,c]}
(H/'efa-pra-attribution.json').write_text(json.dumps(out,indent=2)+'\n')
for r in out['results']:print(json.dumps({k:r[k]for k in('name','metrics','exclusive_nodes_per_region','total_nodes_shared_across_regions','boundary_only_nodes','reused_DAG_nodes','boundary_nodes_total','emitter_boundary_nodes','adjacent_windows')}))
