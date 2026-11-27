from pathlib import Path
HERE=Path(__file__).resolve().parent
source=(HERE/'nks_dp.py').read_text(encoding='utf-8-sig')
insert='''
import json
protected={tuple(r)for r in json.loads((HERE.parent/'physical-folds'/'frozen_engine_rows219.json').read_text())['rows'] if tuple(r) in e.T}
protected.discard((92,1));protected|={(81,0),(111,0),(111,1),(104,0),(128,0)}
def edge(q,p,bit):
 tape={-1:1,**{i:int(v)for i,v in enumerate(p+str(bit))}};before=dict(tape);h=len(p);used=[]
 for _ in range(100):
  if h==len(p)+1:return q,used
  if h not in tape:return None,used
  key=(q,tape[h]);used.append(key);w,d,q=e.T[key];tape[h]=w;h+=d
 return None,used
for q,ns in e.groups.items():
 for p in e.paths[q]:
  node=e.s.subtree(e.tree,p)
  for bit,ch in enumerate(node):
   if not e.s.leaf(ch):
    z,used=edge(q,p,bit);protected.update(used[1:])
protected_states={q for q,b in protected}
free_old={convert(t) for q,ns in e.groups.items() if q in protected_states for t in ns}
for q in free_old:fixed |= (1<<q)
'''
source=source.replace('outside(old)','outside(old)\n'+insert)
source=source.replace("tokens=e.postfix(e.nks_minus('a','b','c'));n=len(tokens)","tokens=e.postfix(e.nks('a','b','c'));n=len(tokens)")
source=source.replace("'node':q,'internal_cfg", "'node':q,'physical_proxy_cost':(masks[q]&~fixed).bit_count(),'internal_cfg")
source=source.replace("results.sort(key=lambda x:(x['metrics']['dag_nodes'],x['metrics']['maximum_depth']))","results.sort(key=lambda x:(x['physical_proxy_cost'],x['metrics']['dag_nodes'],x['metrics']['maximum_depth']))")
source=source.replace('for row in results[:3]:','for row in results[:6]:')
source=source.replace('nks-dp-','physical-dp-')
source=source.replace('New negative-matrix K schema; macro arithmetic contracts inherited but new schema proof and physical allocation still required.','Unchanged K theory, emitter association weighted toward retained engine/helper states. Physical allocation remains required.')
exec(compile(source,'physical_dp','exec'))
