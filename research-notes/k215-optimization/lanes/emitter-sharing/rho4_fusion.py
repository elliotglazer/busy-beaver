from pathlib import Path
import sys,json,hashlib,time
HERE=Path(__file__).resolve().parent; PA=HERE.parent/'formula-encoding'/'pa196-backend'; OUT=HERE/'rho4-fusion';OUT.mkdir(exist_ok=True)
sys.path.insert(0,str(PA));import baseline as e
from pa_word_dp import optimize
base_raw=(PA/'pa-round2-0-0-h5swap.json').read_bytes(); assert hashlib.sha256(base_raw).hexdigest()=='cb95a219e1f4fd9fbd620fd1667312ef31975c24457adf23a01c45fa86aee8bb'
base=e.s.tree(json.loads(base_raw)); rows=e.s.sites(base); oldg=e.s.graph_intervals(rows); roots,_=e.parse(base,503,4209); original=[r[0]for r in roots]
assert original[1]==e.I(e.Q('b',e.Q('c','a')),e.Q('c',e.Q('b','a')))
bundle=original[-1];assert bundle[0]=='I' and bundle[2]=='F'; delta,vk=bundle[1][1:];v,k=vk[1:]
C=e.I(e.Q('a',e.Q('b','c')),e.Q('b',e.Q('a','c')))
forms={'first':e.Nn(e.I(C,bundle[1])),'near-core':e.Nn(e.I(delta,e.I(v,e.I(C,k))))}
removed=e.sp.apply_closed_splices(base,{(786,1085):None}); reports=[]
for label,formula in forms.items():
 t0=time.monotonic();t=optimize(removed,1959,3910,e.postfix(formula),width=2); newrows=e.s.sites(t);ng=e.s.graph_intervals(newrows);assert ng==e.s.graph_arithmetic(newrows)[0]
 newlen=sum(len(e.flat(e.mac[x]))for x in e.postfix(formula));edits=[(786,1085,0),(2258,4209,newlen)]
 def mapped(i):return i+sum(n-(hi-lo)for lo,hi,n in edits if hi<=i)
 def target(i):
  for lo,hi,n in edits:
   if lo<=i<hi:
    assert i==lo,('outside edge into edited interior',i,lo,hi)
    return mapped(lo)
  return mapped(i)
 outside=0
 for i,(op,ds)in enumerate(oldg):
  if any(lo<=i<hi for lo,hi,n in edits):continue
  assert ng[mapped(i)]==[op,[target(d)for d in ds]],i;outside+=1
 actual,_=e.parse(t,503,4209-299+newlen-(4209-2258));assert [r[0]for r in actual]==[original[0]]+original[2:-1]+[formula]
 data=e.s.compact(newrows);fn=label+'.json';(OUT/fn).write_bytes(data)
 rec={'variant':label,'file':fn,'sha256':hashlib.sha256(data).hexdigest(),'metrics':e.s.metrics(t),'exact_outside_CFG_instructions':outside,'exact_emitted_forest':True,'ci1_tail_failures':[i for i,(p,op,a)in enumerate(newrows)if op=='CI'and a==1 and p.endswith('000000')],'seconds':time.monotonic()-t0};reports.append(rec);print(json.dumps(rec),flush=True)
(OUT/'result.json').write_text(json.dumps({'base_sha256':hashlib.sha256(base_raw).hexdigest(),'removed_span':[786,1085],'bundle_span':[2258,4209],'forms':forms,'reports':reports,'scope':'Two bounded token-DP associations only. Proof-safe commutation fusion via guarded double-negation padding reviewed by equality_seed; no literal runtime or kernel theorem implied.'},indent=2)+'\n')