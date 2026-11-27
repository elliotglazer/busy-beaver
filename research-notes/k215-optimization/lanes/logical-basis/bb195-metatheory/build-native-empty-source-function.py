"""An actual function with empty source class has no graph edges."""
from pathlib import Path
from datetime import datetime,timezone
from functools import lru_cache
import ast,copy,hashlib,json
H=Path(__file__).resolve().parent;E=H.parents[2]/'lanes/equality-seed/full-q-n-calculus'
parent=E/'native-empty-bijection-certificate.json';PIN='1e6569cbc2f0de5d053c8e38c482e37e9f1c42b85e7f86184ec407bf14c048cc';assert hashlib.sha256(parent.read_bytes()).hexdigest()==PIN
base=json.loads(parent.read_text());terms=base['terms'];ix={tuple(t):i for i,t in enumerate(terms)};schemas={s['name']:s for s in base['templates']};nodes=[];ni={};hypid=0
builder=H/'native-atom-alpha.py';assert hashlib.sha256(builder.read_bytes()).hexdigest()=='903964497198d751e46b9713f073b5d3e7431f8abd6f274671bd614695302c8f'
exec(compile(ast.Module(body=[n for n in ast.parse(builder.read_text()).body if isinstance(n,ast.FunctionDef)],type_ignores=[]),str(builder),'exec'))
F=T('NUM',1);ZERO=T('NUM',0);num=lambda n:T('NUM',n)
prior=H/'build-native-empty-row-supported-well.py';assert hashlib.sha256(prior.read_bytes()).hexdigest()=='560d6d90a97246fdb61ccc9e9ae36b279e13b78000fd3aac80a73c9f1b6e7925'
exec(compile(ast.Module(body=[n for n in ast.parse(prior.read_text()).body if isinstance(n,ast.FunctionDef) and n.name in ('vac','required')],type_ignores=[]),str(prior),'exec'))
u,v=map(num,(6,7))
def Dom(x):return Q(num(2),I(R(num(1),num(2)),R(x,num(2))))
def allD(x,A):return Q(x,I(Dom(x),A))
App=base['definitions']['App_ruv'];Xu=base['definitions']['Class_Xu'];Yv=base['definitions']['Class_Yv'];EmptyX=base['definitions']['EmptyClass_X'];Range=base['definitions']['Range_fXY'];Fun=base['definitions']['Fun_fXY'];NF=base['definitions']['NoApp']
RB=I(App,AND(Xu,Yv))
assert Range==allD(u,allD(v,RB)) and EmptyX==allD(u,N(Xu)) and NF==allD(u,allD(v,N(App)))
# Preserve an arbitrary negative X(u) while ranging over the second member v.
hn=hyp(N(Xu));hr=hyp(I(Dom(v),RB));hd=hyp(Dom(v));ha=hyp(App)
false=mp(hn,neg_imp_left(mp(mp(hr,hd),ha)))
local=abstract(hn,abstract(hr,abstract(hd,abstract(ha,false))))
assert nodes[local][2]==I(N(Xu),I(I(Dom(v),RB),I(Dom(v),N(App))))
hn=hyp(N(Xu));hr=hyp(allD(v,RB));qn=mp(vac(N(Xu),v),hn)
result=forall_mp(v,hr,forall_mp(v,qn,gen(v,local)))
atv=abstract(hn,abstract(hr,result));assert nodes[atv][2]==I(N(Xu),I(allD(v,RB),allD(v,N(App))))
# Combine both D-relative universal assumptions using the same source variable u.
ha=hyp(I(Dom(u),N(Xu)));hb=hyp(I(Dom(u),allD(v,RB)));hd=hyp(Dom(u))
localu=abstract(ha,abstract(hb,abstract(hd,mp(mp(atv,mp(ha,hd)),mp(hb,hd)))))
he=hyp(EmptyX);hr=hyp(Range)
out=forall_mp(u,hr,forall_mp(u,he,gen(u,localu)))
proof=abstract(he,abstract(hr,out));assert nodes[proof][2]==I(EmptyX,I(Range,NF))
new=[export('emptyClassForcesRangeGraphEmptyFixed',(),proof,diseq=[list(a) for a in sorted(required(proof))])]
he=hyp(EmptyX);hf=hyp(Fun)
out=mp(mp(call('emptyClassForcesRangeGraphEmptyFixed'),he),neg_imp_left(hf))
cor=abstract(he,abstract(hf,out));assert nodes[cor][2]==I(EmptyX,I(Fun,NF))
new.append(export('emptyClassForcesFunctionGraphEmptyFixed',(),cor,diseq=[list(a) for a in sorted(required(cor))]))
cert=dict(base);cert.update(format='native-empty-source-function-graph-v1',templates=base['templates']+new,roots=[s['name'] for s in new],parent_certificate_sha256=PIN)
reader=H/'check-native-irreflexivity-r00.py';assert hashlib.sha256(reader.read_bytes()).hexdigest()=='bc5e209ec3c4d016b91ce0e02ad5a6f19e0318f4b5e7f564422f33398ddf4c89'
body=[]
for st in ast.parse(reader.read_text()).body:
 if isinstance(st,ast.Assign) and isinstance(st.targets[0],ast.Tuple):break
 body.append(st)
env={'__file__':str(reader)};exec(compile(ast.Module(body=body,type_ignores=[]),str(reader),'exec'),env);replay=env['check'];done,sizes,depths,counts=replay(cert)
negative=[]
for mode in ('drop_empty_class','drop_range','swap_source_codomain','wrong_member_GEN','drop_guard','open_HYP'):
 bad=copy.deepcopy(cert);ss=bad['templates'][-2]
 if mode=='drop_empty_class':ss['output']=I(Range,NF)
 elif mode=='drop_range':ss['output']=I(EmptyX,NF)
 elif mode=='swap_source_codomain':ss['output']=I(base['definitions']['EmptyClass_Y'],I(Range,NF))
 elif mode=='wrong_member_GEN':
  rr=next(x for x in ss['proof'] if x['rule']=='GEN' and x['args'][0]==u);rr['args'][0]=v
 elif mode=='drop_guard':ss['disequalities']=ss['disequalities'][1:]
 else:ss['proof'][0]['rule']='HYP'
 try:replay(bad)
 except (AssertionError,KeyError,IndexError):negative.append(mode)
 else:raise AssertionError(mode)
for ss in new:assert all(terms[a][0]==terms[b][0]=='NUM' and terms[a][1]!=terms[b][1] for a,b in ss['disequalities'])
raw=(json.dumps(cert,separators=(',',':'))+'\n').encode();assert len(raw)<1048576,len(raw)
out=H/'native-empty-source-function-certificate.json';assert not out.exists();out.write_bytes(raw)
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'NATIVE_REPLAY_PASS_PENDING_INDEPENDENT_REVIEW','parent_sha256':PIN,'certificate_sha256':hashlib.sha256(raw).hexdigest(),'certificate_bytes':len(raw),'generator_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'templates':len(cert['templates']),'roots':{ss['name']:{'rows':len(ss['proof']),'tree_nodes':sizes[ss['name']],'tree_depth':depths[ss['name']],'guards':len(ss['disequalities'])} for ss in new},'negative_controls':negative,'scope':'Actual graph emptiness from the saved range condition on an empty source class. No X0/D/J/Zero or witness claim.'}
out=H/'native-empty-source-function-check.json';assert not out.exists();out.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report))
