"""Eight equivalent K-core quantifier placements; all source work is bounded."""
from pathlib import Path
import sys,json,itertools,time,hashlib
P=Path(__file__).resolve().parent;L=P.parents[1]
sys.dont_write_bytecode=True
sys.path.insert(0,str(L/'formula-encoding/pa196-backend'))
import baseline as e,compile_k as k
from pa_word_dp import optimize
src=L/'formula-encoding/pa196-backend/pa-round2-0-0-h5swap.json'
assert hashlib.sha256(src.read_bytes()).hexdigest()=='cb95a219e1f4fd9fbd620fd1667312ef31975c24457adf23a01c45fa86aee8bb'
base=e.s.tree(json.loads(src.read_text()));rows0=e.s.sites(base);g0=e.s.graph_intervals(rows0)
I,Q,R,N=e.I,e.Q,e.R,e.Nn
spans=[(3256,3364,'b'),(3871,3979,'b'),(3446,3554,'a')]
oldforest,_=e.parse(base,2258,4209);oldcore=k.safe('a','b','c')
def core(mask):
 a,b,c='a','b','c';sub=k.sub(a,b,c)
 def req(pull):
  x=Q(b,I(R(c,b),c))
  return I(x,Q(b,c)) if pull else Q(b,I(x,c))
 rr=Q(a,I(sub,req(mask&1)))
 wit=I(rr,Q(a,c)) if mask&4 else Q(a,I(rr,c))
 close=Q(b,I(R(c,b),N(wit)))
 return Q(c,I(close,N(req(mask&2))))
def subst(f,old,new):
 if f==old:return new
 if isinstance(f,str):return f
 return f[0],subst(f[1],old,new),subst(f[2],old,new)
results=[];trees={};start=time.monotonic()
for mask in range(8):
 t=base;edits={}
 for i,(lo,hi,var) in enumerate(spans):
  if mask&(1<<i):
   toks=('c',var,'Q','I');edits[lo,hi]=e.sp.serial([e.mac[x]for x in toks])
   t=optimize(t,lo,hi,toks,width=2)
 rr=e.s.sites(t);g=e.s.graph_intervals(rr)
 assert len(rr)==len(rows0) and g==e.s.graph_arithmetic(rr)[0]
 canonical=e.sp.apply_closed_splices(base,edits) if edits else base
 assert e.flat(t)==e.flat(canonical)
 assert g==e.s.graph_intervals(e.s.sites(canonical))
 ast,_=e.parse(t,2258,4209);want=subst(oldforest[0][0],oldcore,core(mask))
 assert len(ast)==1 and ast[0][0]==want
 outside=[j for j in range(len(rr))if not any(lo<=j<hi for lo,hi in edits)]
 assert all(g[j]==g0[j]for j in outside)
 assert all(rr[j][1:]==rows0[j][1:]for j in outside)
 raw=e.s.compact(rr);r={'mask':mask,'metrics':e.s.metrics(t),'source_sha256':hashlib.sha256(raw).hexdigest(),'exact_identity':t==base,'exact_AST_CFG_and_outside_instructions':True,'outside_paths_preserved':all(rr[j][0]==rows0[j][0]for j in outside),'CI1_bad':[i for i,(p,o,a)in enumerate(rr)if o=='CI'and a==1 and p.endswith('000000')]}
 results.append(r);trees[mask]=raw;print(json.dumps(r),flush=True)
for r in sorted(results[1:],key=lambda r:(r['metrics']['dag_nodes'],r['mask']))[:2]:
 name='quantifier-placement-'+str(r['mask'])+'.sites.json';(P/name).write_bytes(trees[r['mask']]);r['source']=name
out={'source_sha256':hashlib.sha256(src.read_bytes()).hexdigest(),'seconds':time.monotonic()-start,'bit_order':['inner_request','root_request','closure_witness'],'results':results,'scope':'Quantifier-pull equivalences use that each antecedent is already closed in the pulled variable. No change to binder names, raw matrix, freshness guard, complete axiom families, or stack count. Source/CFG checks only; no physical or kernel claim.'}
(P/'quantifier-placements-result.json').write_text(json.dumps(out,indent=2)+'\n')
