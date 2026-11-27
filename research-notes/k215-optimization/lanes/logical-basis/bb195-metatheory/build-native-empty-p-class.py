"""The actual empty AS row defines an empty class in the P relation domain."""
from pathlib import Path
from datetime import datetime,timezone
from functools import lru_cache
import ast,json,hashlib,copy
H=Path(__file__).resolve().parent
parent=H/'native-empty-p-domain-certificate.json';PIN='845078a073f85ff0dcaf6224f772a397d081b8fb91cbdcca8911d131ae2c0042'
assert hashlib.sha256(parent.read_bytes()).hexdigest()==PIN
base=json.loads(parent.read_text());terms=base['terms'];ix={tuple(t):i for i,t in enumerate(terms)};schemas={s['name']:s for s in base['templates']};nodes=[];ni={};hypid=0
builder=H/'native-atom-alpha.py';assert hashlib.sha256(builder.read_bytes()).hexdigest()=='903964497198d751e46b9713f073b5d3e7431f8abd6f274671bd614695302c8f'
mod=ast.parse(builder.read_text());exec(compile(ast.Module(body=[n for n in mod.body if isinstance(n,ast.FunctionDef)],type_ignores=[]),str(builder),'exec'))
F=T('NUM',1);ZERO=T('NUM',0)
prior=H/'build-native-empty-row-supported-well.py';assert hashlib.sha256(prior.read_bytes()).hexdigest()=='560d6d90a97246fdb61ccc9e9ae36b279e13b78000fd3aac80a73c9f1b6e7925'
mod=ast.parse(prior.read_text());exec(compile(ast.Module(body=[n for n in mod.body if isinstance(n,ast.FunctionDef) and n.name in ('vac','required')],type_ignores=[]),str(prior),'exec'))
num=lambda n:T('NUM',n)
d,w,r,p,u,v,support,q=[num(n) for n in (1,2,3,5,6,7,14,100)]
def D(x):return Q(w,I(R(d,w),R(x,w)))
def allD(x,A):return Q(x,I(D(x),A))
def iff(A,B):return AND(I(A,B),I(B,A))
def nb(x,y):return AND(Q(q,iff(R(x,q),R(y,q))),Q(q,iff(R(q,x),R(q,y))))
def right(x):return dne(neg_imp_right(x))
def intro(x,y):
 h=hyp(I(nodes[x][2],N(nodes[y][2])))
 return abstract(h,mp(mp(h,x),y))
@lru_cache(None)
def rename(A,pairs):
 m=dict(pairs)
 if A in m:return m[A]
 t=terms[A]
 if t[0] in ('NUM','VAR'):return A
 return T(t[0],rename(t[1],pairs),rename(t[2],pairs))
def map_imp(C,pf):
 A,B=terms[nodes[pf][2]][1:];h=hyp(I(C,A));hc=hyp(C)
 return abstract(h,abstract(hc,mp(pf,mp(h,hc))))
def map_allD(z,pf):return lift(z,map_imp(D(z),pf))
App=base['definitions']['App_ruv'];NR=base['definitions']['NoApp'];Empty=base['definitions']['Empty_r'];P=base['definitions']['P_row3'];Well=base['definitions']['WitnessWell']
Eq=nb(u,v);Cl=allD(u,allD(v,I(App,Eq)))
hn=hyp(N(App));ha=hyp(App);local=abstract(hn,abstract(ha,explode(mp(hn,ha),Eq)))
clpf=map_allD(u,map_allD(v,local));assert nodes[clpf][2]==I(NR,Cl)
new=[export('emptyApplicationsAreClassFixed',(),clpf,diseq=[list(a) for a in sorted(required(clpf))])]
# Explicit diagonal Pair and App, keeping all internal binder roles distinct.
PairDiag=rename(base['definitions']['Pair_uvp'],((v,u),));K=AND(D(p),AND(R(r,p),PairDiag));AppDiag=EX(p,K)
assert AppDiag==rename(App,((v,u),))
line=I(D(p),N(R(r,p)));hl=hyp(line);hk=hyp(K)
false=mp(mp(hl,neg_imp_left(hk)),neg_imp_left(right(hk)))
local=abstract(hl,abstract(hk,false));allimp=lift(p,local)
QnotK=Q(p,N(K));hq=hyp(QnotK);hnq=hyp(N(QnotK));dni=abstract(hq,abstract(hnq,mp(hnq,hq)))
point=compose(allimp,dni);assert nodes[point][2]==I(Empty,N(AppDiag))
he=hyp(Empty);hdu=hyp(D(u));weak=abstract(he,abstract(hdu,mp(point,he)))
emptycl=compose(vac(Empty,u),lift(u,weak));EmptyCl=allD(u,N(AppDiag));assert nodes[emptycl][2]==I(Empty,EmptyCl)
new.append(export('emptyRowHasEmptyDiagonalClassFixed',(),emptycl,diseq=[list(a) for a in sorted(required(emptycl))]))
he=hyp(Empty);both=abstract(he,intro(mp(call('emptyApplicationsAreClassFixed'),mp(call('emptyRowHasNoApplicationsFixed'),he)),mp(call('emptyRowHasEmptyDiagonalClassFixed'),he)))
assert nodes[both][2]==I(Empty,AND(Cl,EmptyCl))
new.append(export('emptyRowHasClassAndEmptyFixed',(),both,diseq=[list(a) for a in sorted(required(both))]))
# Use actual AS empty source and actual support witness; P and class are proved.
S=AND(D(r),Empty);Props=AND(P,AND(Cl,EmptyCl));SupportBody=AND(D(support),AND(Well,Props));RowBody=AND(D(r),EX(support,SupportBody))
hs=hyp(S);hc=hyp(D(support));er=right(hs);nr=mp(call('emptyRowHasNoApplicationsFixed'),er)
pr=mp(call('emptyInitialRelationHasPFixed'),nr);cl=mp(call('emptyApplicationsAreClassFixed'),nr);ec=mp(call('emptyRowHasEmptyDiagonalClassFixed'),er);well=mp(call('emptyRowHasSupportedWellFixedSupport14'),er)
local=abstract(hs,abstract(hc,intro(hc,intro(well,intro(pr,intro(cl,ec))))))
conditional=mp(mp(call('conditionalExistentialMapWithVacuity',support,S,D(support),SupportBody),gen(support,local)),vac(S,support))
source_support=call('asDomainNonempty',d,support,w);hs=hyp(S)
rowmap=abstract(hs,intro(neg_imp_left(hs),mp(mp(conditional,hs),source_support)))
source_row=call('asDomainEmptyAxiom',d,r,p,w);result=mp(contra(lift(r,contra(rowmap))),source_row)
assert nodes[result][2]==EX(r,RowBody)
new.append(export('emptySupportedPClassExistsFixed',(),result,diseq=[list(a) for a in sorted(required(result))]))
cert=dict(base);cert.update(format='native-empty-p-class-v1',templates=base['templates']+new,roots=[s['name'] for s in new],parent_certificate_sha256=PIN,definitions={**base['definitions'],'Class_row3':Cl,'Pair_diagonal':PairDiag,'App_diagonal':AppDiag,'EmptyClass_row3':EmptyCl,'EmptyPClass_support_body':SupportBody,'EmptyPClass_row_body':RowBody})
alltemplates=cert['templates'];byname={s['name']:s for s in alltemplates};keep=set()
def visit(n):
 if n in keep:return
 keep.add(n)
 for row in byname[n]['proof']:
  if row['rule']=='CALL':visit(row['args'][0])
for n in cert['roots']:visit(n)
cert['templates']=[s for s in alltemplates if s['name'] in keep];cert['retained_input_template_indices']=[i for i,s in enumerate(alltemplates) if s['name'] in keep]
reader=H/'check-native-irreflexivity-r00.py';assert hashlib.sha256(reader.read_bytes()).hexdigest()=='bc5e209ec3c4d016b91ce0e02ad5a6f19e0318f4b5e7f564422f33398ddf4c89'
body=[]
for st in ast.parse(reader.read_text()).body:
 if isinstance(st,ast.Assign) and isinstance(st.targets[0],ast.Tuple):break
 body.append(st)
env={'__file__':str(reader)};exec(compile(ast.Module(body=body,type_ignores=[]),str(reader),'exec'),env);replay=env['check'];proved,sizes,depths,counts=replay(cert)
negative=[]
for mode in ('wrong_equality','wrong_diagonal','wrong_class_binder','drop_empty','wrong_support','drop_guard'):
 bad=copy.deepcopy(cert);by={s['name']:s for s in bad['templates']}
 if mode=='wrong_equality':by['emptyApplicationsAreClassFixed']['output']=I(NR,allD(u,allD(v,I(App,E(u,v)))))
 elif mode=='wrong_diagonal':by['emptyRowHasEmptyDiagonalClassFixed']['output']=I(Empty,allD(u,N(App)))
 elif mode=='wrong_class_binder':by['emptyApplicationsAreClassFixed']['output']=I(NR,allD(v,allD(u,I(App,Eq))))
 elif mode=='drop_empty':by['emptyRowHasEmptyDiagonalClassFixed']['output']=EmptyCl
 elif mode=='wrong_support':
  rr=next(x for x in by['emptySupportedPClassExistsFixed']['proof'] if x['rule']=='CALL' and x['args'][0]=='asDomainNonempty');rr['args']=[rr['args'][0],[d,u,w],rr['args'][2]]
 else:by['emptySupportedPClassExistsFixed']['disequalities']=by['emptySupportedPClassExistsFixed']['disequalities'][1:]
 try:replay(bad)
 except (AssertionError,KeyError,IndexError):negative.append(mode)
 else:raise AssertionError(mode)
for ss in new:assert all(terms[a][0]==terms[b][0]=='NUM' and terms[a][1]!=terms[b][1] for a,b in ss['disequalities'])
raw=(json.dumps(cert,separators=(',',':'))+'\n').encode();assert len(raw)<1048576,len(raw)
pout=H/'native-empty-p-class-certificate.json';assert not pout.exists();pout.write_bytes(raw)
rpt={'utc':datetime.now(timezone.utc).isoformat(),'status':'REPLAY_PASS_PENDING_INDEPENDENT_REVIEW','parent_sha256':PIN,'certificate_sha256':hashlib.sha256(raw).hexdigest(),'certificate_bytes':len(raw),'generator_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'templates':len(cert['templates']),'templates_before_prune':len(alltemplates),'roots':{ss['name']:{'compact_rows':len(ss['proof']),'primitive_tree_nodes':sizes[ss['name']],'tree_depth':depths[ss['name']],'constant_guard_count':len(ss['disequalities'])} for ss in new},'negative_controls':negative,'scope':'Actual empty class in the initial supported P domain. U, cardinal D, J and Zero remain separate.'}
pout=H/'native-empty-p-class-check.json';assert not pout.exists();pout.write_text(json.dumps(rpt,indent=2)+'\n');print(json.dumps(rpt))
