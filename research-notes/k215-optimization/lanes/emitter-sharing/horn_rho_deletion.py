from pathlib import Path
import sys,json,hashlib
sys.dont_write_bytecode=True
H=Path(__file__).resolve().parent;L=H.parent;O=H/'horn-rho-deletion';O.mkdir(exist_ok=True)
sys.path.insert(0,str(L/'formula-encoding/pa196-backend'));import baseline as e
from pa_word_dp import optimize
get=lambda a,b:e.sp.serial(e.sp.closed_forest(e.tree,a,b))
mac={'readH':get(131,145),'readD':get(224,238)};expected=e.flat(mac['readH'])+e.flat(mac['readD']);e.mac=mac
jobs=[('pra',H/'horn-rho-replacement/pra254/source.sites.json','6b04896c3cac1d28294fdb8f3957549c6c6abdc527d830569cc498f55e0d960b',120,13),('efa',L/'efa-runtime/efa-native-pa-safe.sites.json','01ee9cce7fc4c6136de62b127ac9b84661b087e948b52b31fdb20566117c7ccb',443,21)]
results=[]
for name,pin,digest,end,m in jobs:
 raw=pin.read_bytes();assert hashlib.sha256(raw).hexdigest()==digest
 old=e.s.tree(json.loads(raw));oldrows=e.s.sites(old);og=e.s.graph_intervals(oldrows)
 new=optimize(old,71,end,list(mac),width=2);rows=e.s.sites(new);ng=e.s.graph_intervals(rows);assert ng==e.s.graph_arithmetic(rows)[0]
 delta=end-99;assert e.flat(new)==e.flat(old)[:71]+expected+e.flat(old)[end:]
 def pos(i):
  if 71<=i<end:
   assert i==71
   return 71
  return i if i<71 else i-delta
 checked=0
 for i,(op,ds)in enumerate(og):
  if 71<=i<end:continue
  assert ng[pos(i)]==[op,[pos(d)for d in ds]],(name,i);checked+=1
 data=e.s.compact(rows);dest=O/(name+'-readers-only.sites.json');dest.write_bytes(data)
 result={'name':name,'parent':str(pin),'parent_sha256':digest,'source':str(dest),'source_sha256':hashlib.sha256(data).hexdigest(),'old_span':[71,end],'new_span':[71,99],'removed_leaves':delta,'new_stack_heads':m,'before':e.s.metrics(old),'metrics':e.s.metrics(new),'outside_CFG_checked':checked,'CI1_tail_bad':[i for i,(p,op,a)in enumerate(rows)if op=='CI'and a==1 and p.endswith('000000')],'scope':'Exact source deletion and outside CFG check only; command theory and physical runtime separate.'}
 results.append(result);print(json.dumps(result),flush=True)
(O/'source-results.json').write_text(json.dumps(results,indent=2)+'\n')
