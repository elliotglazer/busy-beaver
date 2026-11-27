"""Five adjacent pairs of complete, unrestricted logical emissions; identity controls."""
from pathlib import Path
import sys,json,hashlib,time
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE/'pa196-backend'))
import baseline as e
from pa_word_dp import optimize
s,sp=e.s,e.sp
BASE=HERE/'pa196-backend/pa-round2-0-0-h5swap.json'
sha=hashlib.sha256(BASE.read_bytes()).hexdigest();assert sha=='cb95a219e1f4fd9fbd620fd1667312ef31975c24457adf23a01c45fa86aee8bb'
tree=s.tree(json.loads(BASE.read_text()));rows=s.sites(tree);oldg=s.graph_intervals(rows)
spans=[(503,786),(786,1085),(1085,1381),(1381,1677),(1677,1908),(1908,2258)]
asts=[]
for a,b in spans:
 f,_=e.parse(tree,a,b);assert len(f)==1;asts.append(f[0][0])
reports=[]
for i in range(5):
 a,b=spans[i][0],spans[i+1][1]
 for swap in (False,True):
  forms=[asts[i+1],asts[i]] if swap else [asts[i],asts[i+1]]
  toks=sum((e.postfix(f) for f in forms),());first=toks[0]
  toks=('Z','L'+first)+toks[1:] if first in ('a','b','c') else toks
  start=time.monotonic()
  t=optimize(tree,a,b,toks,width=2)
  rr=s.sites(t);g=s.graph_intervals(rr);assert len(rr)==len(rows)
  got,_=e.parse(t,a,b);assert [f for f,_,_ in got]==forms
  assert g==s.graph_arithmetic(rr)[0]
  for j in list(range(a))+list(range(b,len(rows))):
   assert rr[j][1:]==rows[j][1:]
   assert g[j]==oldg[j],(j,g[j],oldg[j])
  canonical=sp.serial([e.mac[x] for x in toks]);cg=s.graph_intervals(s.sites((canonical,('CH',None))))[:-1]
  for j,(ef,ds) in enumerate(cg):
   want=[ef,[a+d for d in ds]]
   assert g[a+j]==want,(i,swap,j)
  raw=s.compact(rr);r={'pair':[i+1,i+2],'swap':swap,'metrics':s.metrics(t),'sha256':hashlib.sha256(raw).hexdigest(),'seconds':time.monotonic()-start}
  if r['metrics']['dag_nodes']<=197:
   name=f'adjacent-emissions-{i+1}-{int(swap)}.sites.json';(HERE/name).write_bytes(raw);r['file']=name
  reports.append(r);print(json.dumps(r),flush=True)
(HERE/'adjacent-emissions-result.json').write_text(json.dumps({'source':str(BASE),'source_sha256':sha,'reports':reports,'scope':'Only complete logical head order changes; per-head families unchanged. All emitted formulas, all local CFGs and untouched instructions/control edges verified. Exact completeness compiler must update axiom-stack row index for swapped heads. No literal allocation inferred.'},indent=2)+'\n')
