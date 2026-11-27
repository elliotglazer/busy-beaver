"""Concrete native vacuity at24/25/26 for the exact canonical C1 empty premise."""
from pathlib import Path
from functools import lru_cache,wraps
from collections import Counter
from datetime import datetime,timezone
import ast,copy,hashlib,json,time
H=Path(__file__).resolve().parent;W=H.parents[2];K=W/'lanes/k-schema/viable-alternative';start=time.monotonic()
p=H/'native-r-only-library-q218.json';PIN='3616f0eacb87e4f1261621014cd2fd47f825f99a93a7cf698bfa063a97e99c36';assert hashlib.sha256(p.read_bytes()).hexdigest()==PIN
base=json.loads(p.read_text());original=copy.deepcopy(base);terms=base['terms'];ix={tuple(t):i for i,t in enumerate(terms)};schemas={s['name']:s for s in base['templates']};nodes=[];ni={};hypid=0
builder=H/'native-atom-alpha.py';assert hashlib.sha256(builder.read_bytes()).hexdigest()=='903964497198d751e46b9713f073b5d3e7431f8abd6f274671bd614695302c8f'
exec(compile(ast.Module(body=[n for n in ast.parse(builder.read_text()).body if isinstance(n,ast.FunctionDef)],type_ignores=[]),str(builder),'exec'))
F=T('NUM',1);ZERO=T('NUM',0)
driver=K/'build_native_recursive_example.py';DP='03b85864995b80f6248d2ae93c03b2bc5b3f4ea2aa587be18bf1f2ce9fddb5b3';assert hashlib.sha256(driver.read_bytes()).hexdigest()==DP
stack=[];trace=[];branches=Counter()
exec(compile(ast.Module(body=[n for n in ast.parse(driver.read_text()).body if isinstance(n,ast.FunctionDef)],type_ignores=[]),str(driver),'exec'))
req=H/'build-native-empty-row-supported-well.py';assert hashlib.sha256(req.read_bytes()).hexdigest()=='560d6d90a97246fdb61ccc9e9ae36b279e13b78000fd3aac80a73c9f1b6e7925'
exec(compile(ast.Module(body=[n for n in ast.parse(req.read_text()).body if isinstance(n,ast.FunctionDef) and n.name=='required'],type_ignores=[]),str(req),'exec'))
defpath=K/'x0-full-definition-block-v1.json';DEF='07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f';assert hashlib.sha256(defpath.read_bytes()).hexdigest()==DEF;definition=json.loads(defpath.read_text());dt=definition['terms']
@lru_cache(None)
def decode(i):
 t=dt[i]
 if t[0]=='NUM':assert t==['NUM',1];return ('F',)
 if t[0]=='I':return ('I',decode(t[1]),decode(t[2]))
 if t[0]=='R':
  a,b=dt[t[1]],dt[t[2]];assert a[0]==b[0]=='NUM' and a[1]>0 and b[1]>0;return ('R',a[1],b[1])
 assert t[0]=='Q' and dt[t[1]][0]=='NUM' and dt[t[1]][1]>0
 return ('Q',dt[t[1]][1],decode(t[2]))
@lru_cache(None)
def importterm(i):
 t=dt[i];return T(t[0],importterm(t[1]),importterm(t[2])) if t[0] in ('I','Q','R','E') else T(*t)
ec=decode(definition['roots']['EmptyClass_X17']);cl=decode(definition['roots']['Class_X17']);ff=('F',);both=('I',('I',cl,('I',ec,ff)),ff)
assert fv(ec)==fv(cl)==fv(both)=={1,17} and 19 in labs(ec) and 19 in labs(cl)
assert enc(ec)==importterm(definition['roots']['EmptyClass_X17']) and enc(cl)==importterm(definition['roots']['Class_X17'])

# New concrete siblings; prior certificates and their definitions are untouched.
assert set(labs(ec))=={1,17,19,20,21,22,23,24,4096} and not ({24,25,26}&fv(ec))
new=[];branch_deltas={}
for z in (24,25,26):
 assert time.monotonic()-start<20
 before=branches.copy();p=Vac(ec,z)
 assert nodes[p][2]==I(enc(ec),Q(numeral(z),enc(ec)))
 sc=export('canonicalEmptyClass17VacuousAt'+str(z),(),p,diseq=[list(v)for v in sorted(required(p))])
 assert not sc['parameters'] and not sc['guards']
 assert all(terms[x][0]==terms[y][0]=='NUM' and terms[x][1]!=terms[y][1] for x,y in sc['disequalities'])
 new.append(sc);branch_deltas[str(z)]=dict(branches-before)
assert branch_deltas['24'].get('V_same_binder',0)>0 and not branch_deltas['25'].get('V_same_binder',0) and not branch_deltas['26'].get('V_same_binder',0) and not stack
cert=dict(base);cert.update(format='native-canonical-c1-empty-premise-vacuity24-26-v1',templates=base['templates']+new,roots=[s['name']for s in new],parent_certificate_sha256=PIN,definition_sha256=DEF,recursive_driver_sha256=DP,definitions={'CanonicalEmptyClass_X17':enc(ec),'VacuityLabel24':numeral(24),'VacuityLabel25':numeral(25),'VacuityLabel26':numeral(26)},meaning='Three actual closed native EC17->Q24 EC17, EC17->Q25 EC17 and EC17->Q26 EC17 for exact canonical EmptyClass_X17 source284. Bound24 is paid by recursive Vac/Alpha;25/26 are label-absent but still proved by native rows. No extra axiom, Class premise or C1 theorem.')
assert cert['templates'][:95]==original['templates'] and cert['terms'][:len(original['terms'])]==original['terms']
reader=H/'check-native-library-q218.py';assert hashlib.sha256(reader.read_bytes()).hexdigest()=='b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750'
body=[]
for n in ast.parse(reader.read_text()).body:
 if isinstance(n,ast.Assign)and isinstance(n.targets[0],ast.Tuple):break
 body.append(n)
env={'__file__':str(reader)};exec(compile(ast.Module(body=body,type_ignores=[]),str(reader),'exec'),env);replay=env['ns']['replay'];done,sizes,depths,counts=replay(cert)
negative=[]
for offset,z in enumerate((24,25,26)):
 for mode in ('missing_guard','wrong_GEN','erase_consequent','bind_free17','open_HYP','self_MP','wrong_quantifier_vacuity'):
  assert time.monotonic()-start<24
  bad=copy.deepcopy(cert);sc=bad['templates'][95+offset];ts=bad['terms'];pool={tuple(t):j for j,t in enumerate(ts)}
  def add(*a):
   if a not in pool:pool[a]=len(ts);ts.append(list(a))
   return pool[a]
  if mode=='missing_guard':sc['disequalities']=sc['disequalities'][1:]
  elif mode=='wrong_GEN':next(r for r in sc['proof']if r['rule']=='GEN')['args'][0]=add('NUM',17)
  elif mode=='erase_consequent':sc['output']=enc(ec)
  elif mode=='bind_free17':sc['output']=add('I',enc(ec),add('Q',add('NUM',17),enc(ec)))
  elif mode=='open_HYP':sc['proof'][0]['rule']='HYP'
  elif mode=='self_MP':
   j=next(j for j,r in enumerate(sc['proof'])if r['rule']=='MP');sc['proof'][j]['args'][0]=j
  else:next(r for r in sc['proof']if r['rule']=='CALL'and r['args'][0]=='quantifierVacuityQuantifiedInput')['args'][0]='conditionalPrecompose'
  try:replay(bad)
  except(AssertionError,KeyError,IndexError,ValueError,TypeError):negative.append(str(z)+':'+mode)
  else:raise AssertionError(('corruption accepted',z,mode))
assert time.monotonic()-start<25 and len(terms)<50000 and len(nodes)<50000
raw=(json.dumps(cert,separators=(',',':'))+'\n').encode();assert len(raw)<2*1048576
out=H/'native-canonical-c1-empty-vacuity24-26-certificate.json'
with out.open('xb')as f:f.write(raw)
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'CONCRETE_EC24_EC25_EC26_NATIVE_REPLAY_PASS_PENDING_INDEPENDENT_REVIEW','certificate_sha256':hashlib.sha256(raw).hexdigest(),'parent_sha256':PIN,'definition_sha256':DEF,'driver_sha256':DP,'generator_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'bytes':len(raw),'templates':len(done),'terms':len(terms),'builder_nodes':len(nodes),'branches':dict(branches),'branch_deltas':branch_deltas,'roots':{sc['name']:{'rows':len(sc['proof']),'tree_nodes':sizes[sc['name']],'tree_depth':depths[sc['name']],'guards':len(sc['disequalities'])}for sc in new},'negative_controls':negative,'elapsed_seconds':time.monotonic()-start,'scope':cert['meaning']}
with(H/'native-canonical-c1-empty-vacuity24-26-check.json').open('x',encoding='utf-8')as f:f.write(json.dumps(report,indent=2)+'\n')
print(json.dumps(report,indent=2))

