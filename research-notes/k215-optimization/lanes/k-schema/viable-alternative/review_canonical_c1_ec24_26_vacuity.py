"""Independent exact-X0-premise reconstruction and bounded native DAG replay."""
from pathlib import Path
from functools import lru_cache
from collections import Counter
import ast,copy,hashlib,json,time
W=Path(__file__).resolve().parents[3]
H=W/'lanes/logical-basis/bb195-metatheory'
K=W/'lanes/k-schema/viable-alternative'
started=time.monotonic()
def load(p,pin):
 raw=p.read_bytes();assert hashlib.sha256(raw).hexdigest()==pin
 assert len(raw)<3*1048576
 return json.loads(raw)
CP='3391bc104a5cd43c49a763cd5c56d67f39bf6ac34f0f14c65c1a36a7204a9e93'
PP='3616f0eacb87e4f1261621014cd2fd47f825f99a93a7cf698bfa063a97e99c36'
SP='07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f'
C=load(H/'native-canonical-c1-empty-vacuity24-26-certificate.json',CP)
P=load(H/'native-r-only-library-q218.json',PP)
S=load(K/'x0-full-definition-block-v1.json',SP)
reader=H/'check-native-library-q218.py'
assert hashlib.sha256(reader.read_bytes()).hexdigest()=='b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750'
base_reader=W/'lanes/equality-seed/full-q-n-calculus/review_native_implication_transport.py'
assert hashlib.sha256(base_reader.read_bytes()).hexdigest()=='e5c1ef4a68cd35245203af5062dd8320c0f258728b2aeda5e680889bd71e934e'
body=[]
for node in ast.parse(reader.read_text()).body:
 if isinstance(node,ast.Assign) and isinstance(node.targets[0],ast.Tuple):break
 body.append(node)
env={'__file__':str(reader)}
exec(compile(ast.Module(body=body,type_ignores=[]),str(reader),'exec'),env)
replay=env['ns']['replay']
NAMES=['canonicalEmptyClass17VacuousAt'+str(z)for z in(24,25,26)]
def check(c):
 assert time.monotonic()-started<24
 assert len(c['templates'])==98 and len(c['terms'])<50000 and c['roots']==NAMES
 assert c['parent_certificate_sha256']==PP and c['definition_sha256']==SP
 assert c['source_pin']=='70cfd2c7fb18e49ac47d0e2ce9b578f4d3ef69943a8bad1efd72d167cea5ddfd'
 assert c['templates'][:95]==P['templates'] and c['terms'][:len(P['terms'])]==P['terms']
 ts=c['terms'];pool={tuple(t):j for j,t in enumerate(ts)}
 num=lambda n:pool['NUM',n]
 op=lambda k,a,b:pool[k,a,b]
 I=lambda a,b:op('I',a,b)
 Q=lambda n,a:op('Q',num(n),a)
 R=lambda a,b:op('R',num(a),num(b))
 N=lambda a:I(a,num(1))
 And=lambda a,b:N(I(a,N(b)))
 Or=lambda a,b:I(N(a),b)
 Iff=lambda a,b:And(I(a,b),I(b,a))
 Ex=lambda n,a:N(Q(n,N(a)))
 def Nb(x,y):return And(Q(4096,Iff(R(x,4096),R(y,4096))),Q(4096,Iff(R(4096,x),R(4096,y))))
 def D(x,d):return Q(19+d,I(R(1,19+d),R(x,19+d)))
 def AD(d,body):
  x=19+d;return Q(x,I(D(x,d+1),body(x,d+1)))
 def ED(d,body):
  x=19+d;return Ex(x,And(D(x,d+1),body(x,d+1)))
 def Sing(x,z,d):return AD(d,lambda u,e:Iff(R(z,u),Nb(u,x)))
 def Dbl(x,y,z,d):return AD(d,lambda u,e:Iff(R(z,u),Or(Nb(u,x),Nb(u,y))))
 def Pair(x,y,p,d):return ED(d,lambda s,e:ED(e,lambda t,f:And(Sing(x,s,f),And(Dbl(x,y,t,f),Dbl(s,t,p,f)))))
 def App(x,y,d):return ED(d,lambda p,e:And(R(17,p),Pair(x,y,p,e)))
 ec=AD(0,lambda x,d:N(App(x,x,d)))
 @lru_cache(None)
 def imp(j):
  t=S['terms'][j]
  return pool[tuple(t)] if t[0]=='NUM' else pool[t[0],imp(t[1]),imp(t[2])]
 assert S['roots']['EmptyClass_X17']==284 and ec==imp(284)
 assert c['definitions']=={'CanonicalEmptyClass_X17':ec,**{'VacuityLabel'+str(z):num(z)for z in(24,25,26)}}
 @lru_cache(None)
 def fv(j):
  t=ts[j]
  if t[0]=='NUM':assert t==['NUM',1];return frozenset()
  if t[0]=='R':
   assert all(ts[k][0]=='NUM' and ts[k][1]>0 for k in t[1:]);return frozenset(ts[k][1] for k in t[1:])
  if t[0]=='I':return fv(t[1])|fv(t[2])
  assert t[0]=='Q' and ts[t[1]][0]=='NUM' and ts[t[1]][1]>0
  return fv(t[2])-{ts[t[1]][1]}
 def binders(j):
  todo=[j];seen=set();out=set()
  while todo:
   k=todo.pop()
   if k in seen:continue
   seen.add(k);t=ts[k]
   if t[0]=='I':todo.extend(t[1:])
   elif t[0]=='Q':out.add(ts[t[1]][1]);todo.append(t[2])
  return out
 for sc,z in zip(c['templates'][-3:],(24,25,26)):
  assert sc['parameters']==[] and sc['guards']==[]
  assert fv(ec)=={1,17} and binders(ec)=={19,20,21,22,23,24,4096}
  assert (z in binders(ec))==(z==24)
  assert sc['output']==I(ec,Q(z,ec))
  assert all(ts[x][0]==ts[y][0]=='NUM' and ts[x][1]!=ts[y][1] for x,y in sc['disequalities'])
  assert all(r['rule'] in ('CALL','MP','GEN','SYM') for r in sc['proof'])
  assert sum(r['rule']=='CALL'and r['args'][0]=='vacuityThroughRetract'for r in sc['proof'])==(1 if z==24 else 0)
 assert not any(r['rule']in('HYP','SUBST','ALPHA','GATE','CODE_ALIAS_R00')for sc in c['templates']for r in sc['proof'])
 proved,sizes,depths,counts=replay(c)
 return {'definitions':{'empty':ec},'free_labels':[1,17],'bound24_present_25_26_absent':True,
  'roots':{s['name']:{'rows':len(s['proof']),'guards':len(s['disequalities']),'tree_nodes':sizes[s['name']],'tree_depth':depths[s['name']],'rules':dict(Counter(r['rule'] for r in s['proof'])),'retract_calls':sum(r['rule']=='CALL' and r['args'][0]=='vacuityThroughRetract' for r in s['proof'])} for s in c['templates'][-3:]}}

result=check(C);neg=[]
for idx,z in((95,24),(96,25),(97,26)):
 for mode in('wrong_GEN','wrong_fresh_GEN','wrong_retract','erase_consequent','bind_free17','open_HYP','self_MP','unknown_SUBST','drop_guard','change_source'):
  if mode in('wrong_fresh_GEN','wrong_retract')and z!=24:continue
  d=copy.deepcopy(C);sc=d['templates'][idx];pool={tuple(t):j for j,t in enumerate(d['terms'])}
  if mode=='wrong_GEN':next(r for r in sc['proof']if r['rule']=='GEN'and d['terms'][r['args'][0]]==['NUM',z])['args'][0]=pool['NUM',17]
  elif mode=='wrong_fresh_GEN':next(r for r in sc['proof']if r['rule']=='GEN'and d['terms'][r['args'][0]]==['NUM',4097])['args'][0]=pool['NUM',z]
  elif mode=='wrong_retract':next(r for r in sc['proof']if r['rule']=='CALL'and r['args'][0]=='vacuityThroughRetract')['args'][0]='conditionalPrecompose'
  elif mode=='erase_consequent':sc['output']=d['definitions']['CanonicalEmptyClass_X17']
  elif mode=='bind_free17':d['terms'][d['terms'][sc['output']][2]][1]=pool['NUM',17]
  elif mode=='open_HYP':sc['proof'][0]['rule']='HYP'
  elif mode=='unknown_SUBST':sc['proof'][0]['rule']='SUBST'
  elif mode=='self_MP':
   j,r=next((j,r)for j,r in enumerate(sc['proof'])if r['rule']=='MP');r['args'][0]=j
  elif mode=='drop_guard':sc['disequalities'].pop()
  else:d['definitions']['CanonicalEmptyClass_X17']=d['definitions']['VacuityLabel24']
  try:check(d)
  except(AssertionError,KeyError,IndexError,ValueError,TypeError,StopIteration):neg.append(str(z)+'_'+mode)
  else:raise AssertionError(('accepted mutation',idx,mode))
 # Directly replay each missing guard, without relying on any expected guard count.
 for j in range(len(C['templates'][idx]['disequalities'])):
  d=copy.deepcopy(C);d['templates'][idx]['disequalities'].pop(j)
  try:replay(d)
  except(AssertionError,KeyError,IndexError,ValueError,TypeError):neg.append(str(z)+'_actual_missing_guard_'+str(j))
  else:raise AssertionError(('guard unnecessary',idx,j))
assert time.monotonic()-started<25
result.update(status='INDEPENDENT_CANONICAL_EC24_25_26_VACUITY_PASS',certificate_sha256=CP,parent_sha256=PP,source_definition_sha256=SP,
 checker_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),templates_replayed=98,negative_controls=neg,seconds=time.monotonic()-started,
 source_review_conditions=[],required_corrections=[],scope='Three exact closed native EC284 implies Q24/25/26 EC284. No Class premise, whole C2/X0, numerical totality or Lean/MM0 kernel result.')
out=W/'lanes/k-schema/viable-alternative/canonical-c1-ec24-26-vacuity-independent-check.json'
with out.open('xb')as f:f.write((json.dumps(result,indent=2)+'\n').encode())
print(json.dumps(result,indent=2))
