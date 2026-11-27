from pathlib import Path
import sys,json,hashlib
sys.dont_write_bytecode=True
HERE=Path(__file__).resolve().parent; L=HERE.parent
sys.path.insert(0,str(L/'formula-encoding'/'pa196-backend'))
import baseline as e
from pa_word_dp import optimize
out=HERE/'horn-rho-replacement';out.mkdir(exist_ok=True)
get=lambda a,b:e.sp.serial(e.sp.closed_forest(e.tree,a,b))
mac={'readH':get(131,145),'readD':get(224,238),'push2':e.sp.serial([e.mac['Z'],('CI',1),('CI',1)])}
for q in mac.values():assert e.s.boundary(q)==(0,0,False)
replacement=e.sp.serial(list(mac.values()));assert e.sp.size(replacement)==49
e.mac=mac
jobs=[('pra',L/'pra-runtime/pra-native-pa.sites.json','58573c8f074c845c369c81b4ea826aca7277911c08fcdd8d385cc6c649a7448e'),('efa',L/'efa-runtime/efa-native-pa-safe.sites.json','01ee9cce7fc4c6136de62b127ac9b84661b087e948b52b31fdb20566117c7ccb')]
results=[]
for name,file,digest in jobs:
 raw=file.read_bytes();assert hashlib.sha256(raw).hexdigest()==digest
 old=e.s.tree(json.loads(raw));rows=e.s.sites(old);og=e.s.graph_intervals(rows)
 assert e.flat(old)[71:443]==e.flat(e.tree)[131:503]
 new=optimize(old,71,443,list(mac),width=2);nr=e.s.sites(new);ng=e.s.graph_intervals(nr);assert ng==e.s.graph_arithmetic(nr)[0]
 assert e.flat(new)==e.flat(old)[:71]+e.flat(replacement)+e.flat(old)[443:]
 def pos(i):
  if 71<=i<443:
   assert i==71
   return 71
  return i if i<71 else i-323
 checked=0
 for i,(op,ds)in enumerate(og):
  if 71<=i<443:continue
  assert ng[pos(i)]==[op,[pos(d)for d in ds]],(name,i,ng[pos(i)],op,ds)
  checked+=1
 data=e.s.compact(nr);fn=out/(name+'-rho-dummy2.sites.json');fn.write_bytes(data)
 r={'name':name,'source':str(fn),'source_sha256':hashlib.sha256(data).hexdigest(),'original_sha256':digest,'old_metrics':e.s.metrics(old),'metrics':e.s.metrics(new),'old_span':[71,443],'new_span':[71,120],'replacement_tokens':list(mac),'outside_CFG_instructions':checked,'CI1_tail_bad':[i for i,(p,op,a)in enumerate(nr)if op=='CI'and a==1 and p.endswith('000000')],'scope':'source-only; rho8 replaced by dummy2, both native reads retained; no literal-runtime or kernel claim'}
 results.append(r);print(json.dumps(r),flush=True)
(out/'result.json').write_text(json.dumps(results,indent=2)+'\n')
(out/'replacement.json').write_bytes(e.s.compact(e.s.sites(replacement)))
