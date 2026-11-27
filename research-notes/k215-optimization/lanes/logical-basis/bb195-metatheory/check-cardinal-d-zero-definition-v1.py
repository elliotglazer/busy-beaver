"""Source reconstruction and bounded corruption controls for cardinal D/Zero."""
from pathlib import Path
from functools import lru_cache
from datetime import datetime,timezone
import copy,hashlib,importlib.util,json,time
START=time.monotonic();H=Path(__file__).resolve().parent;W=H.parents[2];K=W/'lanes/k-schema/viable-alternative'
CP='95d941d12011851d1118f3b86af6b7647e5f309561bc352c7a0a193b9c2381ec';PP='07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f'
def load(p,pin):
 raw=p.read_bytes();assert hashlib.sha256(raw).hexdigest()==pin and len(raw)<=3*1024*1024;return json.loads(raw)
C=load(H/'cardinal-d-zero-definition-v1.json',CP);P=load(K/'x0-full-definition-block-v1.json',PP)
p=K/'expand_x0_composition_block_v1.py';assert hashlib.sha256(p.read_bytes()).hexdigest()=='e1121a17c837d7b4f381409244343be73ac7586b60059f0455ccdc625bf04684'
spec=importlib.util.spec_from_file_location('cardinal_reference_initial',p);m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m)
e=m.X0CompositionExpander(C['free_labels'],node_cap=100000,depth_cap=128,seconds=25)
# Explicit current-U wrappers reconstructed from the original relation type.
def au(body):return e.AllRel(lambda A:e.I(e.P(A),e.I(e.U(A),body(A))))
def eu(body):return e.ExRel(lambda A:e.And(e.P(A),e.And(e.U(A),body(A))))
def ac(body):return au(lambda A:e.I(e.Class(A),body(A)))
def comp(g,f,h):return e.AllD(lambda x:e.AllD(lambda z:e.Iff(e.App(h,x,z),e.ExD(lambda y:e.And(e.App(f,x,y),e.App(g,y,z))))))
def c1(X):return ac(lambda Y:ac(lambda Z:au(lambda f:au(lambda g:e.I(e.And(e.Fun(f,X,Y),e.Fun(g,Y,Z)),eu(lambda h:e.And(e.Fun(h,X,Z),comp(g,f,h))))))))
def c2(X):
 def forpoint(y):
  def forY(Y):
   single=e.AllD(lambda x:e.Iff(e.App(Y,x,x),e.Nb(x,y)))
   return e.I(single,eu(lambda f:e.And(e.Fun(f,X,Y),e.AllD(lambda x:e.I(e.App(X,x,x),e.App(f,x,y))))))
  return ac(forY)
 return e.AllD(forpoint)
def c3(X):return ac(lambda Y:au(lambda f:e.I(e.Bij(f,X,Y),eu(lambda g:e.And(e.Bij(g,Y,X),e.AllD(lambda x:e.AllD(lambda y:e.Iff(e.App(g,y,x),e.App(f,x,y)))))))))
def x0(X):return e.And(e.Class(X),e.And(c1(X),e.And(c2(X),c3(X))))
def hereditary(X):return ac(lambda Y:e.I(e.Subset(Y,X),x0(Y)))
def card(X):return e.And(e.Class(X),hereditary(X))
def zero(X):return e.And(card(X),e.EmptyClass(X))
X=(17,18)
ref={'NoApp_X17':e.NoApp(X),'CardinalHereditary_X17':hereditary(X),'CardinalD_X17':card(X),'Zero_X17':zero(X),'CurrentZeroTyped_X17':e.And(e.UDomain(X),zero(X)),'CurrentZeroWitness':eu(zero)}
# Reference roots sharing the old X0 source must remain literal named syntax.
refold={'Class_X17':e.Class(X),'EmptyClass_X17':e.EmptyClass(X),'UDomain_X17':e.UDomain(X),'X0Composition_X17':c1(X),'X0Constant_X17':c2(X),'X0Inverse_X17':c3(X),'X0_X17':x0(X),'EmptyClassImpliesX0_X17':e.I(e.And(e.Class(X),e.EmptyClass(X)),x0(X)),'AllCurrentRelationsEmptyClassImpliesX0':au(lambda A:e.I(e.And(e.Class(A),e.EmptyClass(A)),x0(A)))}
def check(c):
 assert time.monotonic()-START<25
 assert c['terms'][:len(P['terms'])]==P['terms'] and c['full_x0_parent_sha256']==PP and c['retained_parent_nodes']==len(P['terms'])
 assert c['domain_parameter']==1 and c['probe']==4096 and c['binder_floor']==19 and c['free_labels']==P['free_labels']
 ts=c['terms'];pool={tuple(t):j for j,t in enumerate(ts)};assert len(pool)==len(ts)
 @lru_cache(None)
 def importref(j):
  t=e.terms[j];return pool[tuple(t)] if t[0]=='NUM' else pool[t[0],importref(t[1]),importref(t[2])]
 assert c['roots']=={name:importref(r) for name,r in {**refold,**ref}.items()}
 for name,r in P['roots'].items():assert c['roots'][name]==r
 @lru_cache(None)
 def fv(j):
  t=ts[j]
  if t[0]=='NUM':assert t[1]==1;return frozenset()
  if t[0]=='R':
   assert all(ts[k][0]=='NUM' and type(ts[k][1])is int and ts[k][1]>0 for k in t[1:]);return frozenset(ts[k][1] for k in t[1:])
  if t[0]=='I':return fv(t[1])|fv(t[2])
  assert t[0]=='Q' and ts[t[1]][0]=='NUM' and type(ts[t[1]][1])is int and ts[t[1]][1]>0;return fv(t[2])-{ts[t[1]][1]}
 fvs={name:sorted(fv(c['roots'][name])) for name in ref}
 assert all(v==([1] if name=='CurrentZeroWitness' else [1,17,18] if name=='CurrentZeroTyped_X17' else [1,17]) for name,v in fvs.items())
 # Independently inspect cardinal quantified class Y and the active X0 depth.
 j=c['roots']['CardinalHereditary_X17'];roles={}
 for label in (19,20):
  t=ts[j];assert t[0]=='Q' and ts[t[1]]==['NUM',label];t=ts[t[2]];assert t[0]=='I';roles['D'+str(label)]=t[1];j=t[2]
 for name in ('Well_Y19_20','P_Y19','U_Y19','Class_Y19','Subset_Y19_X17'):
  t=ts[j];assert t[0]=='I';roles[name]=t[1];j=t[2]
 roles['X0_Y19_depth2']=j
 assert fv(roles['Subset_Y19_X17'])=={1,17,19} and fv(j)=={1,19}
 # X0(Y) begins Class(Y), whose first member is21 at active depth2.
 def both(j):
  t=ts[j];assert t[0]=='I' and ts[t[2]]==['NUM',1];t=ts[t[1]];assert t[0]=='I';left=t[1];n=ts[t[2]];assert n[0]=='I' and ts[n[2]]==['NUM',1];return left,n[1]
 cl,clauses=both(j);assert cl==roles['Class_Y19'];assert ts[cl][0]=='Q' and ts[ts[cl][1]]==['NUM',21]
 clx,her=both(c['roots']['CardinalD_X17']);assert clx==c['roots']['Class_X17'] and her==c['roots']['CardinalHereditary_X17']
 dc,empt=both(c['roots']['Zero_X17']);assert dc==c['roots']['CardinalD_X17'] and empt==c['roots']['EmptyClass_X17']
 return fvs,roles
fvs,roles=check(C);negative=[]
for mode in ('replace_X0_by_atom','drop_Class','use_AS_D_as_cardinal_D','drop_zero_domain','drop_U','drop_support','reverse_subset','wrong_binder_depth','erase_current_typing'):
 b=copy.deepcopy(C);r=b['roots'];ts=b['terms'];pool={tuple(t):j for j,t in enumerate(ts)}
 if mode=='replace_X0_by_atom':ts[roles['X0_Y19_depth2']]=['NUM',1]
 elif mode=='drop_Class':r['CardinalD_X17']=r['CardinalHereditary_X17']
 elif mode=='use_AS_D_as_cardinal_D':r['CardinalD_X17']=roles['D19']
 elif mode=='drop_zero_domain':r['Zero_X17']=r['EmptyClass_X17']
 elif mode=='drop_U':ts[roles['U_Y19']]=['NUM',1]
 elif mode=='drop_support':r['CurrentZeroTyped_X17']=r['Zero_X17']
 elif mode=='reverse_subset':
  # Change the inner implication in the actual binary-subset matrix.
  j=roles['Subset_Y19_X17']
  for _ in range(2):j=ts[ts[j][2]][2]
  assert ts[j][0]=='I';ts[j]=['I',ts[j][2],ts[j][1]]
 elif mode=='wrong_binder_depth':ts[roles['Class_Y19']][1]=pool['NUM',19]
 else:r['CurrentZeroWitness']=r['Zero_X17']
 try:check(b)
 except (AssertionError,KeyError,IndexError,ValueError):negative.append(mode)
 else:raise AssertionError(mode)
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'SOURCE_DEFINITION_CHECKS_PASS_PENDING_INDEPENDENT_REVIEW','artifact_sha256':CP,'checker_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'nodes':len(C['terms']),'reference_nodes':len(e.terms),'retained_parent_nodes':len(P['terms']),'free_labels':fvs,'hereditary_roles':roles,'negative_controls':negative,'seconds':time.monotonic()-START,'scope':'Definition expansion and identity only. All X0/proof/Zero/J and same-witness existence obligations remain unproved by this artifact.'}
out=H/'cardinal-d-zero-definition-check.json';assert not out.exists();out.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report))
