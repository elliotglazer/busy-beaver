"""Fully expanded supported-relation Well from an empty D-relative AS row."""
from pathlib import Path
from datetime import datetime,timezone
from functools import lru_cache
import ast,json,hashlib,copy
H=Path(__file__).resolve().parent;W=H.parents[2]
source=W/'lanes/equality-seed/full-q/concrete-interpretation/supported-relations.txt'
SPIN='cbf348431188c84554d5f0173ca67d45a7a75dc19e11e9bd219273c6609064f6'
assert hashlib.sha256(source.read_bytes()).hexdigest()==SPIN
parent=H/'native-r-only-library-q218.json';PIN='3616f0eacb87e4f1261621014cd2fd47f825f99a93a7cf698bfa063a97e99c36'
assert hashlib.sha256(parent.read_bytes()).hexdigest()==PIN
base=json.loads(parent.read_text());terms=base['terms'];ix={tuple(t):i for i,t in enumerate(terms)}
schemas={s['name']:s for s in base['templates']};nodes=[];ni={};hypid=0
builder=H/'native-atom-alpha.py';assert hashlib.sha256(builder.read_bytes()).hexdigest()=='903964497198d751e46b9713f073b5d3e7431f8abd6f274671bd614695302c8f'
mod=ast.parse(builder.read_text());exec(compile(ast.Module(body=[n for n in mod.body if isinstance(n,ast.FunctionDef)],type_ignores=[]),str(builder),'exec'))
F=T('NUM',1);ZERO=T('NUM',0)
num=lambda n:T('NUM',n)
d,w,r,c,p,u,v,ps,pt,k,q=[num(n) for n in (1,2,3,4,5,6,7,8,9,10,100)]
def iff(A,B):return AND(I(A,B),I(B,A))
def nb(a,b):return AND(Q(q,iff(R(a,q),R(b,q))),Q(q,iff(R(q,a),R(q,b))))
def D(x):return Q(w,I(R(d,w),R(x,w)))
def allD(x,A):return Q(x,I(D(x),A))
def exD(x,A):return EX(x,AND(D(x),A))
def sing(x,s):return allD(k,iff(R(s,k),nb(k,x)))
def dbl(x,y,t):return allD(k,iff(R(t,k),I(N(nb(k,x)),nb(k,y))))
Pair=exD(ps,exD(pt,AND(sing(u,ps),AND(dbl(u,v,pt),dbl(ps,pt,p)))))
Ante=AND(R(r,p),Pair);Consequent=AND(R(c,u),R(c,v));B=I(Ante,Consequent)
Well=allD(p,allD(u,allD(v,B)))
Empty=allD(p,N(R(r,p)))
@lru_cache(None)
def vac(A,z):
 if A==F:return call('falsityVacuity',z)
 t=terms[A]
 if t[0]=='R':return call('primitiveMembershipVacuity',t[1],t[2],z)
 if t[0]=='I':return mp(mp(call('implicationVacuityQuantifiedAntecedent',z,t[1],t[2]),gen(z,vac(t[1],z))),vac(t[2],z))
 assert t[0]=='Q'
 return mp(call('quantifierVacuityQuantifiedInput',t[1],z,t[2]),gen(t[1],vac(t[2],z)))
@lru_cache(None)
def required(n):
 kind,args,form,hyps=nodes[n];assert not hyps
 if kind=='CALL':
  old=schemas[args[0]];pairs=tuple(zip(old['parameters'],args[1]));assert not old['guards']
  return frozenset(tuple(sorted((inst(a,pairs),inst(b,pairs)))) for a,b in old.get('disequalities',[]))
 if kind=='MP':return required(args[0])|required(args[1])
 if kind=='GEN':return required(args[1])
 assert kind in ('H1','H2','H3','H4','H5','H6','SYM');return frozenset()
Z=N(R(r,p));hz=hyp(Z);hdu=hyp(D(u));hdv=hyp(D(v));ha=hyp(Ante)
false=mp(hz,neg_imp_left(ha));conclusion=explode(false,Consequent)
raw=abstract(hz,abstract(hdu,abstract(hdv,abstract(ha,conclusion))))
assert nodes[raw][2]==I(Z,I(D(u),I(D(v),B)))
# Quantify v while paying vacuity for both outer antecedents.
hz=hyp(Z);hdu=hyp(D(u))
qz=mp(vac(Z,v),hz);qdu=mp(vac(D(u),v),hdu)
qresult=forall_mp(v,qdu,forall_mp(v,qz,gen(v,raw)))
at_v=abstract(hz,abstract(hdu,qresult))
assert nodes[at_v][2]==I(Z,I(D(u),allD(v,B)))
# Quantify u; the only surviving outer antecedent is Z.
hz=hyp(Z);quz=mp(vac(Z,u),hz)
at_u=abstract(hz,forall_mp(u,quz,gen(u,at_v)))
assert nodes[at_u][2]==I(Z,allD(u,allD(v,B)))
# Under the p-domain condition, use the corresponding empty-row instance.
hline=hyp(I(D(p),Z));hdp=hyp(D(p))
line=abstract(hline,abstract(hdp,mp(at_u,mp(hline,hdp))))
he=hyp(Empty);closed=abstract(he,forall_mp(p,he,gen(p,line)))
assert nodes[closed][2]==I(Empty,Well)
new=export('emptyRowHasSupportedWellFixed',(),closed,diseq=[list(x) for x in sorted(required(closed))])
cert=dict(base);cert.update(format='native-empty-row-supported-well-fixed-v1',templates=base['templates']+[new],roots=[new['name']],parent_certificate_sha256=PIN,
 source_definition_sha256=SPIN,definitions={'D_r':D(r),'D_c':D(c),'Pair_uvp':Pair,'Empty_r':Empty,'Well_rc':Well},
 labels={'domain_parameter':1,'domain_binder':2,'row':3,'support':4,'pair':5,'left':6,'right':7,'pair_singleton':8,'pair_doubleton':9,'member_probe':10,'neighborhood_probe':100})
pout=H/'native-empty-row-supported-well-certificate.json';assert not pout.exists()
raw=(json.dumps(cert,separators=(',',':'))+'\n').encode();assert len(raw)<1048576;pout.write_bytes(raw)
reader=H/'check-native-library-q218.py';assert hashlib.sha256(reader.read_bytes()).hexdigest()=='b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750'
body=[]
for st in ast.parse(reader.read_text()).body:
 if isinstance(st,ast.Assign) and isinstance(st.targets[0],ast.Tuple):break
 body.append(st)
env={'__file__':str(reader)};exec(compile(ast.Module(body=body,type_ignores=[]),str(reader),'exec'),env)
replay=env['ns']['replay'];proved,sizes,depths,counts=replay(cert)
negatives=[]
for mode in ('drop_empty_premise','drop_vacuity_guard','wrong_outer_binder','wrong_support_row'):
 bad=copy.deepcopy(cert);ss=bad['templates'][-1]
 if mode=='drop_empty_premise':ss['output']=Well
 elif mode=='drop_vacuity_guard':ss['disequalities']=ss['disequalities'][1:]
 elif mode=='wrong_outer_binder':[row for row in ss['proof'] if row['rule']=='GEN'][-1]['args'][0]=u
 else:ss['output']=I(Empty,allD(p,allD(u,allD(v,I(Ante,AND(R(u,c),R(v,c)))))))
 try:replay(bad)
 except (AssertionError,KeyError,IndexError):negatives.append(mode)
 else:raise AssertionError(mode)
checks=[[terms[a][1],terms[b][1]] for a,b in new['disequalities']]
assert all(terms[a][0]==terms[b][0]=='NUM' for a,b in new['disequalities']) and all(a!=b for a,b in checks)
rpt={'utc':datetime.now(timezone.utc).isoformat(),'status':'REPLAY_PASS_PENDING_INDEPENDENT_REVIEW','source_definition_sha256':SPIN,'parent_sha256':PIN,
 'certificate_sha256':hashlib.sha256(raw).hexdigest(),'certificate_bytes':len(raw),'generator_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
 'root':new['name'],'compact_rows':len(new['proof']),'primitive_tree_nodes':sizes[new['name']],'tree_depth':depths[new['name']],
 'negative_controls':negatives,'constant_guards_verified':checks,
 'scope':'Exact fully expanded Empty_D(row3)->Well_D(row3,support4), with D-relative Pair and neighborhood equality. No relation existence or arithmetic-domain claim.'}
pout=H/'native-empty-row-supported-well-check.json';assert not pout.exists();pout.write_text(json.dumps(rpt,indent=2)+'\n');print(json.dumps(rpt))
