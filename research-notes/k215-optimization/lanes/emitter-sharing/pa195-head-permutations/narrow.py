from pathlib import Path
import sys,json,time,hashlib,itertools,collections,functools
sys.dont_write_bytecode=True
H=Path(r'C:/Users/glaze/Documents/Codex/2026-11-12/k215-optimization/lanes/emitter-sharing/pa195-head-permutations');H.mkdir(exist_ok=True)
L=H.parent.parent
sys.path.insert(0,str(L/'formula-encoding/pa196-backend'));import baseline as e
raw=(L/'formula-encoding/pa196-backend/sites196.json').read_bytes();assert hashlib.sha256(raw).hexdigest()=='7204b25d70f0bc6fbc5fbb19d0ccdcb3fa88f9d63fa3610ca0b1c950617d34f9'
base=e.s.tree(json.loads(raw));oldrows=e.s.sites(base);oldg=e.s.graph_intervals(oldrows);forest,_=e.parse(base,503,2258)
spans=[(1085,1165,1247,2),(1381,1463,1543,3),(1908,1989,2123,5)]
@functools.lru_cache(None)
def layouts(xs):
 if len(xs)==1:return xs
 return tuple((a,b)for i in range(1,len(xs))for a in layouts(xs[:i])for b in layouts(xs[i:]))
options=[]
for lo,mid,hi,ix in spans:
 chunks=tuple(e.sp.closed_forest(base,mid,hi)+e.sp.closed_forest(base,lo,mid))
 vals=[]
 for t in layouts(chunks):
  assert e.flat(t)==e.flat(base)[mid:hi]+e.flat(base)[lo:mid]
  vals.append(t)
 options.append(vals)
started=time.monotonic();results=[];best=[];counts=collections.Counter();valid=0
for mask in range(8):
 choices=[opt if mask&(1<<j) else [None]for j,opt in enumerate(options)]
 for ids,ts in enumerate(itertools.product(*choices)):
  if time.monotonic()-started>30:break
  edits={(spans[j][0],spans[j][2]):t for j,t in enumerate(ts)if t is not None}
  if not edits:new=base
  else:new=e.sp.apply_closed_splices(base,edits)
  metrics=e.s.metrics(new);counts[metrics['dag_nodes']]+=1
  ok=metrics['maximum_zero_run']<=6
  ci=[i for i,(p,o,a)in enumerate(e.s.sites(new))if o=='CI'and a==1 and p.endswith('000000')]
  ok=ok and not ci;valid+=ok
  score=(not ok,metrics['dag_nodes'],metrics['maximum_zero_run'],metrics['maximum_depth'])
  info={'mask':mask,'layout_id':ids,'metrics':metrics,'CI1_bad':ci,'admissible':ok}
  results.append(info)
  if mask:best.append((score,len(results)-1,new));best.sort(key=lambda x:x[:2]);best=best[:3]
 else:continue
 break
saved=[]
for rank,(score,i,new)in enumerate(best):
 info=results[i];mask=info['mask'];rows=e.s.sites(new);ng=e.s.graph_intervals(rows);assert ng==e.s.graph_arithmetic(rows)[0]
 expect=[f[0]for f in forest]
 for j,(_,_,_,ix)in enumerate(spans):
  if mask&(1<<j):
   _,p,(_,q,r)=expect[ix];expect[ix]=e.I(q,e.I(p,r))
 actual,_=e.parse(new,503,2258);assert [f[0]for f in actual]==expect
 changed=[(lo,hi)for j,(lo,mid,hi,ix)in enumerate(spans)if mask&(1<<j)]
 for n,(op,ds)in enumerate(oldg):
  if not any(lo<=n<hi for lo,hi in changed):assert ng[n]==oldg[n],n
 paths=[n for n in range(len(rows))if not any(lo<=n<hi for lo,hi in changed)and rows[n][0]!=oldrows[n][0]]
 data=e.s.compact(rows);out=H/f'narrow-{rank}.sites.json';out.write_bytes(data)
 saved.append({**info,'source':str(out),'sha256':hashlib.sha256(data).hexdigest(),'changed_spans':changed,'outside_cfg_preserved':True,'outside_path_changes':paths,'forest_AST_verified':True})
report={'method':'Exchange retained closed P/Q forests, exhaust all their binary associations; at most30sec.','baseline_sha256':hashlib.sha256(raw).hexdigest(),'option_counts':list(map(len,options)),'count':len(results),'seconds':time.monotonic()-started,'dag_histogram':dict(sorted(counts.items())),'admissible_count':valid,'saved':saved}
(H/'narrow-result.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report))
