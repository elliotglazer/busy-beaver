from pathlib import Path
import sys,json,hashlib,time
sys.dont_write_bytecode=True
H=Path(__file__).resolve().parent;L=H.parent;O=H/'fused-witness-orders'
sys.path.insert(0,str(L/'formula-encoding/pa196-backend'));import baseline as e
from pa_word_dp import optimize
raw=(L/'formula-encoding/pa196-backend/pa-round2-0-0-h5swap.json').read_bytes();base=e.s.tree(json.loads(raw));oldrows=e.s.sites(base);og=e.s.graph_intervals(oldrows);oldforest,_=e.parse(base,503,4209);bundle=oldforest[-1][0]
selected=json.loads((O/'selected.json').read_text());results=[]
def tup(v):return tuple(map(tup,v))if isinstance(v,list)else v
for rank,sel in enumerate(selected):
 start=time.monotonic();tokens=tuple(sel['tokens']);new=optimize(base,503,2258,tokens,width=2);rows=e.s.sites(new);ng=e.s.graph_intervals(rows);assert ng==e.s.graph_arithmetic(rows)[0]
 actual,_=e.parse(new,503,4127);expected=[tup(sel['forms'][name])for name in sel['order']]+[bundle];assert[f for f,_,_ in actual]==expected
 assert e.flat(new)[:503]==e.flat(base)[:503] and e.flat(new)[2176:]==e.flat(base)[2258:]
 def pos(i):
  if 503<=i<2258:
   assert i==503
   return 503
  return i if i<503 else i-82
 checked=0
 for i,(op,ds)in enumerate(og):
  if 503<=i<2258:continue
  assert ng[pos(i)]==[op,[pos(d)for d in ds]],i;checked+=1
 data=e.s.compact(rows);dest=O/f'dp-{rank}.sites.json';dest.write_bytes(data)
 r={'rank':rank,'order':sel['order'],'y_a_d':sel['y_a_d'],'source':str(dest),'source_sha256':hashlib.sha256(data).hexdigest(),'metrics':e.s.metrics(new),'exact_AST_and_outside_CFG':True,'outside_checked':checked,'CI1_tail_bad':[i for i,(p,o,a)in enumerate(rows)if o=='CI'and a==1 and p.endswith('000000')],'seconds':time.monotonic()-start}
 results.append(r);print(json.dumps(r),flush=True)
(O/'dp-result.json').write_text(json.dumps(results,indent=2)+'\n')
