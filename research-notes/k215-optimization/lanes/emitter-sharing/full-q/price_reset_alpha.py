"""One bounded alpha-renaming screen for the closed reset AS sentence."""
from pathlib import Path
from itertools import permutations
import sys,json,hashlib,time,datetime
sys.dont_write_bytecode=True
H=Path(__file__).resolve().parent;L=H.parent.parent
sys.path[:0]=[str(L/'q-machine/full-first-order'),str(L/'formula-encoding/pa196-backend'),str(L/'physical-folds')]
import as_baseline as b
import pa_word_dp as dp
from ci1_tail_guard import ci1_bad_sites

def rename(f,m):
 if isinstance(f,str):return m.get(f,f)
 return(f[0],rename(f[1],m),rename(f[2],m))
started=time.monotonic();results=[];best=[]
for values in permutations('0123'):
 if time.monotonic()-started>90:break
 mapping=dict(zip('0123',values));theory=rename(b.reset,mapping);assert not b.free(theory)
 raw,tokens,outside=b.make(theory);ro=b.s.sites(raw);graph=b.s.graph_intervals(ro);dp.e.mac=b.mac;begun=time.monotonic()
 rec={'map_0123':''.join(values),'raw_metrics':b.s.metrics(raw)}
 try:new=dp.optimize(raw,2258,len(ro)-154,tokens,width=1,zero_bound=6)
 except(RuntimeError,ValueError)as ex:rec.update(status='BOUNDED_NO_OUTPUT',error=str(ex),seconds=time.monotonic()-begun);results.append(rec);continue
 rr=b.s.sites(new);assert [x[1:]for x in rr]==[x[1:]for x in ro]
 assert b.s.graph_intervals(rr)==b.s.graph_arithmetic(rr)[0]==graph
 assert rr[:2258]==ro[:2258]and rr[-154:]==ro[-154:]
 inv=dict(zip(values,'0123'));assert rename(theory,inv)==b.reset
 metrics=b.s.metrics(new);bad=ci1_bad_sites(rr);rec.update(status='ALPHA_WORD_AND_CFG_PASS',metrics=metrics,ci1_bad_sites=bad,seconds=time.monotonic()-begun)
 results.append(rec);print(json.dumps(rec),flush=True)
 if metrics['maximum_zero_run']<=6 and not bad:
  data=b.s.compact(rr);best.append(((metrics['dag_nodes'],metrics['maximum_depth'],''.join(values)),data,dict(rec)))
  best=sorted(best,key=lambda x:x[0])[:2]
saved=[]
for i,(_,data,rec)in enumerate(best):
 p=H/f'as-reset-alpha-best{i}.sites.json';p.write_bytes(data);rec.update(source=str(p),source_sha256=hashlib.sha256(data).hexdigest());saved.append(rec)
report={'utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'variants_checked':len(results),'seconds':time.monotonic()-started,'limits':'24alpha permutations,90sec start-next limit; each existingDP bound35sec/35000nodes; width1; only2sources retained','results':results,'saved':saved,'scope':'Bijection of bound variable names0..3 in closed reset only; all seven logical heads and EqVac/MemVac wrapper unchanged. No physical allocation.'}
(H/'as-reset-alpha-result.json').write_text(json.dumps(report,indent=2)+'\n');print('FINAL',json.dumps({'checked':len(results),'seconds':report['seconds'],'best':saved}),flush=True)
