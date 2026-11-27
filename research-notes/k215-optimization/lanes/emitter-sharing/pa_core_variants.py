from pathlib import Path
import sys,json,time,hashlib,itertools
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'formula-encoding'/'pa196-backend'))
import baseline as e
import compile_k as k
from pa_word_dp import optimize
s,sp=e.s,e.sp
I,Q,R,N=e.I,e.Q,e.R,e.Nn

def form(contra,swap):
 a,b,c='a','b','c';m=c
 req=k.reqsafe(b,c,m);r=Q(a,I(k.sub(a,b,c),req));wit=Q(a,I(r,m));mem=R(c,b)
 clos=Q(b,I(wit,N(mem)) if contra else I(mem,N(wit)))
 return Q(c,I(req,N(clos)) if swap else I(clos,N(req)))
reports=[]
for contra,swap in itertools.product([0,1],repeat=2):
 f=form(contra,swap);tokens=e.postfix(f);first=tokens[0]
 tok=('Z','L'+first)+tokens[1:] if first in ('a','b','c') else tokens
 t=optimize(k.flip_h5(e.tree),2746,3557,tok,width=2)
 rows=s.sites(t);length=sum(len(e.flat(e.mac[x]))for x in tokens);ast,_=e.parse(t,2746,2746+length);assert ast[0][0]==f and len(ast)==1
 count=k.outside_binding(t,length);raw=s.compact(rows);name=f'pa-core-{contra}{swap}.json';(HERE/name).write_bytes(raw)
 r={'file':name,'contra':contra,'swap':swap,'metrics':s.metrics(t),'sha256':hashlib.sha256(raw).hexdigest(),'outside_instructions_bound':count,'semantic_scope':'pointwise classical equivalences only; requests remain safe pulled form'};reports.append(r);print(json.dumps(r),flush=True)
(HERE/'pa-core-variants-result.json').write_text(json.dumps(reports,indent=2)+'\n')
