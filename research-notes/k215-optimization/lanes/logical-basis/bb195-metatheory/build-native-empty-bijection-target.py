"""Finite native proof: a bijection out of an empty class has empty target."""
from pathlib import Path
from functools import lru_cache
from datetime import datetime,timezone
from collections import Counter
import ast,copy,hashlib,json,time
H=Path(__file__).resolve().parent;start=time.monotonic()
parent=H/'native-empty-source-function-certificate.json';PIN='ae6510449e239887c2f73a86e60234afdbc3ae6c6fbcab88173b5ad21ab559d7';assert hashlib.sha256(parent.read_bytes()).hexdigest()==PIN
base=json.loads(parent.read_text());original=copy.deepcopy(base);terms=base['terms'];ix={tuple(t):i for i,t in enumerate(terms)};schemas={s['name']:s for s in base['templates']};nodes=[];ni={};hypid=0
builder=H/'native-atom-alpha.py';assert hashlib.sha256(builder.read_bytes()).hexdigest()=='903964497198d751e46b9713f073b5d3e7431f8abd6f274671bd614695302c8f'
exec(compile(ast.Module(body=[s for s in ast.parse(builder.read_text()).body if isinstance(s,ast.FunctionDef)],type_ignores=[]),str(builder),'exec'))
F=T('NUM',1);ZERO=T('NUM',0);num=lambda n:T('NUM',n)
prior=H/'build-native-empty-row-supported-well.py';assert hashlib.sha256(prior.read_bytes()).hexdigest()=='560d6d90a97246fdb61ccc9e9ae36b279e13b78000fd3aac80a73c9f1b6e7925'
exec(compile(ast.Module(body=[s for s in ast.parse(prior.read_text()).body if isinstance(s,ast.FunctionDef) and s.name in ('vac','required')],type_ignores=[]),str(prior),'exec'))
def right(p):return dne(neg_imp_right(p))
def Dom(z):return Q(num(2),I(R(num(1),num(2)),R(z,num(2))))
def allD(z,A):return Q(z,I(Dom(z),A))
u,v=map(num,(6,7));Du,Dv=Dom(u),Dom(v)
App=base['definitions']['App_ruv'];Xu=base['definitions']['Class_Xu'];Yv=base['definitions']['Class_Yv'];NF=base['definitions']['NoApp'];EXX=base['definitions']['EmptyClass_X'];EYY=base['definitions']['EmptyClass_Y'];Fun=base['definitions']['Fun_fXY'];Onto=base['definitions']['Onto_fY'];Bij=base['definitions']['Bij_fXY']
assert NF==allD(u,allD(v,N(App))) and EXX==allD(u,N(Xu)) and EYY==allD(v,N(Yv))
EXPRE=EX(u,AND(Du,App));assert Onto==allD(v,I(Yv,EXPRE))
new=[]
def save(name,p):
 s=export(name,(),p,diseq=[list(a) for a in sorted(required(p))])
 assert all(terms[a][0]==terms[b][0]=='NUM' and terms[a][1]!=terms[b][1] for a,b in s['disequalities'])
 new.append(s);return s
# The paid converse of quantifier distribution, in this exact instance:
# (Du -> Qv B) -> Qv(Du -> B), where v is absent from Du.
# The proof uses the cases Du and not Du, via double-negation elimination.
A=Du;B=I(Dv,N(App));G=Q(v,I(A,B))
hna=hyp(N(A));ha=hyp(A)
negative_local=abstract(hna,abstract(ha,explode(mp(hna,ha),B)))
negative=compose(neg_vac(v,A,vac(A,v)),lift(v,negative_local))
positive=lift(v,call('k',B,A))
hh=hyp(I(A,Q(v,B)));hng=hyp(N(G))
pa=dne(mp(contra(negative),hng));pg=mp(positive,mp(hh,pa))
push=abstract(hh,dne(abstract(hng,mp(hng,pg))))
assert nodes[push][2]==I(I(Du,Q(v,B)),Q(v,I(Du,B)))
C=I(Du,B)
commuted=compose(lift(u,push),ax('H2',u,v,C))
assert nodes[commuted][2]==I(NF,Q(v,Q(u,C)))
# Under Dv, Q_u C refutes every D-relative preimage. Vac(Dv,u) is paid.
pair=AND(Du,App);hc=hyp(C);hdv=hyp(Dv);hp=hyp(pair)
local=abstract(hc,abstract(hdv,abstract(hp,mp(mp(mp(hc,neg_imp_left(hp)),hdv),right(hp)))))
assert nodes[local][2]==I(C,I(Dv,N(pair)))
hqc=hyp(Q(u,C));hdv=hyp(Dv)
qnpair=forall_mp(u,mp(vac(Dv,u),hdv),mp(lift(u,local),hqc))
he=hyp(EXPRE)
noexists=abstract(hqc,abstract(hdv,abstract(he,mp(he,qnpair))))
assert nodes[noexists][2]==I(Q(u,C),I(Dv,N(EXPRE)))
first=compose(commuted,lift(v,noexists));assert nodes[first][2]==I(NF,allD(v,N(EXPRE)))
save('emptyGraphHasNoPreimageFixed',first)
# Onto maps a target member to an existential preimage; the two Dv guards
# are combined pointwise before the final universal closure.
hn=hyp(I(Dv,N(EXPRE)));ho=hyp(I(Dv,I(Yv,EXPRE)));hd=hyp(Dv);hy=hyp(Yv)
local=abstract(hn,abstract(ho,abstract(hd,abstract(hy,mp(mp(hn,hd),mp(mp(ho,hd),hy))))))
hnf=hyp(NF);honto=hyp(Onto)
qneg=mp(call('emptyGraphHasNoPreimageFixed'),hnf)
empty=forall_mp(v,honto,forall_mp(v,qneg,gen(v,local)))
second=abstract(hnf,abstract(honto,empty));assert nodes[second][2]==I(NF,I(Onto,EYY))
save('emptySurjectionHasEmptyTargetFixed',second)
# Consume the exact previously proved empty-source function lemma.
HYP=AND(EXX,Bij);hh=hyp(HYP);hex=neg_imp_left(hh);hb=right(hh)
hfun=neg_imp_left(hb);honto=right(right(hb))
assert nodes[hfun][2]==Fun and nodes[honto][2]==Onto
hnf=mp(mp(call('emptyClassForcesFunctionGraphEmptyFixed'),hex),hfun)
last=abstract(hh,mp(mp(call('emptySurjectionHasEmptyTargetFixed'),hnf),honto))
assert nodes[last][2]==I(HYP,EYY)
save('emptyBijectionHasEmptyTargetFixed',last)
cert=dict(base);cert.update(format='native-empty-bijection-target-v1',templates=base['templates']+new,roots=[s['name'] for s in new],parent_certificate_sha256=PIN,definitions={**base['definitions'],'TargetPreimage':EXPRE,'NoPreimageAtEachTarget':allD(v,N(EXPRE)),'EmptySourceBijectionPremise':HYP},meaning='Exact fixed-label EmptyClass_D(X11) AND Bij_D(f3,X11,Y12) implies EmptyClass_D(Y12), via the existing function emptiness theorem and exact Onto. No U witness, inverse graph, hygienic-X0, final domain or kernel theorem.')
assert cert['templates'][:112]==original['templates'] and cert['terms'][:len(original['terms'])]==original['terms']
reader=H/'check-native-irreflexivity-r00.py';assert hashlib.sha256(reader.read_bytes()).hexdigest()=='bc5e209ec3c4d016b91ce0e02ad5a6f19e0318f4b5e7f564422f33398ddf4c89'
body=[]
for s in ast.parse(reader.read_text()).body:
 if isinstance(s,ast.Assign) and isinstance(s.targets[0],ast.Tuple):break
 body.append(s)
env={'__file__':str(reader)};exec(compile(ast.Module(body=body,type_ignores=[]),str(reader),'exec'),env);replay=env['check'];done,sizes,depths,counts=replay(cert)
negative=[]
for mode in ('drop_empty_source','drop_bijection','replace_onto_by_range','wrong_H2_order','wrong_outer_GEN','wrong_inner_GEN','wrong_function_supplier','missing_vacuity_guard','open_HYP','self_MP','wrong_target'):
 bad=copy.deepcopy(cert);a,b,c=bad['templates'][-3:];ts=bad['terms'];pool={tuple(t):j for j,t in enumerate(ts)}
 def add(*t):
  if t not in pool:pool[t]=len(ts);ts.append(list(t))
  return pool[t]
 if mode=='drop_empty_source':c['output']=add('I',Bij,EYY)
 elif mode=='drop_bijection':c['output']=add('I',EXX,EYY)
 elif mode=='replace_onto_by_range':b['output']=add('I',NF,add('I',base['definitions']['Range_fXY'],EYY))
 elif mode=='wrong_H2_order':
  rr=next(rr for rr in a['proof'] if rr['rule']=='H2');rr['args'][0],rr['args'][1]=rr['args'][1],rr['args'][0]
 elif mode in ('wrong_outer_GEN','wrong_inner_GEN'):
  z,w=(v,u) if mode=='wrong_outer_GEN' else (u,v)
  next(rr for rr in a['proof'] if rr['rule']=='GEN' and rr['args'][0]==z)['args'][0]=w
 elif mode=='wrong_function_supplier':next(rr for rr in c['proof'] if rr['rule']=='CALL' and rr['args'][0]=='emptyClassForcesFunctionGraphEmptyFixed')['args'][0]='emptyClassForcesRangeGraphEmptyFixed'
 elif mode=='missing_vacuity_guard':a['disequalities']=a['disequalities'][1:]
 elif mode=='open_HYP':c['proof'][0]['rule']='HYP'
 elif mode=='self_MP':
  j=next(j for j,rr in enumerate(c['proof']) if rr['rule']=='MP');c['proof'][j]['args'][0]=j
 else:c['output']=add('I',HYP,EXX)
 try:replay(bad)
 except (AssertionError,KeyError,IndexError,ValueError):negative.append(mode)
 else:raise AssertionError(mode)
assert time.monotonic()-start<25
raw=(json.dumps(cert,separators=(',',':'))+'\n').encode();assert len(raw)<1048576
out=H/'native-empty-bijection-target-certificate.json';assert not out.exists();out.write_bytes(raw)
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'NATIVE_REPLAY_PASS_PENDING_INDEPENDENT_REVIEW','certificate_sha256':hashlib.sha256(raw).hexdigest(),'parent_sha256':PIN,'generator_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'bytes':len(raw),'templates':len(done),'terms':len(terms),'builder_nodes':len(nodes),'roots':{s['name']:{'rows':len(s['proof']),'tree_nodes':sizes[s['name']],'tree_depth':depths[s['name']],'guards':[[terms[a][1],terms[b][1]] for a,b in s['disequalities']],'rules':dict(Counter(rr['rule'] for rr in s['proof']))} for s in new},'negative_controls':negative,'elapsed_seconds':time.monotonic()-start,'scope':'Fixed-label inverse-clause prerequisite only. No inverse graph witness, U typing, hygienic-X0 alignment, full X0/D/J or kernel theorem.'}
out=H/'native-empty-bijection-target-check.json';assert not out.exists();out.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report))
