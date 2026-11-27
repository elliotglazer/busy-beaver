from pathlib import Path
import sys,json,hashlib,itertools
HERE=Path(__file__).resolve().parent;sys.path.insert(0,str(HERE.parent/'formula-encoding/pa196-backend'))
import baseline as e
from pa_retention import examine
G,_=e.b.decoder_map(e.T,e.tree);target=next(n for n in G[1350]if e.sp.size(n)==106);w=e.flat(target)
reports=[]
for si,name in enumerate(['../formula-encoding/pa196-backend/pa-k-positive.json','pa-positive-rotation-0.json','pa-positive-rotation-1.json']):
 src=HERE/name;t=e.s.tree(json.loads(src.read_text()));word=e.flat(t);starts=[i for i in range(len(word)-len(w)+1)if word[i:i+len(w)]==w]
 for flags in itertools.product([0,1],repeat=len(starts)):
  if not any(flags):continue
  edits={(p,p+len(w)):target for p,x in zip(starts,flags)if x}
  try:new=e.sp.apply_closed_splices(t,edits)
  except AssertionError:continue
  rows=e.s.sites(new)
  assert e.flat(new)==word and e.s.graph_intervals(rows)==e.s.graph_arithmetic(rows)[0]==e.s.graph_intervals(e.s.sites(t))
  raw=e.s.compact(rows);name=f'pa-positive-forced1350-{si}-'+''.join(map(str,flags))+'.json';p=HERE/name;p.write_bytes(raw)
  r=examine(p);r.update(sha256=hashlib.sha256(raw).hexdigest(),edits=[list(x)for x in edits]);reports.append(r);print(json.dumps({k:r[k]for k in ['source','metrics','new_roles','fixed_states','retained_1350','incompatible_old']}),flush=True)
(HERE/'pa-positive-forced1350-result.json').write_text(json.dumps(reports,indent=2)+'\n')
