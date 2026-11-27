"""Independent bounded review of the exact source-position C2 edge theorem."""
from pathlib import Path
from functools import lru_cache
from collections import Counter
from datetime import datetime,timezone
import ast,copy,hashlib,json,time
START=time.monotonic();H=Path(__file__).resolve().parent;W=H.parents[2];K=W/'lanes/k-schema/viable-alternative'
CP='43f098ccbdcb3c953378f98e4120c9be92340cec309fa4d7d20234ac7afc8688';SP='07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f';PP='65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c'
def load(p,pin):
 raw=p.read_bytes();assert len(raw)<3*1024*1024 and hashlib.sha256(raw).hexdigest()==pin;return json.loads(raw)
C=load(K/'native-actual-c2-constant-edge-certificate.json',CP);S=load(K/'x0-full-definition-block-v1.json',SP);P=load(K/'native-neighborhood-probe-change-certificate.json',PP)
assert C['templates'][:97]==P['templates'] and C['terms'][:len(P['terms'])]==P['terms'] and C['source_pin']==P['source_pin'] and C['parent_certificate_sha256']==PP
assert len(C['templates'])==98
# Exact numeric-expression DAG identity, independent of producer term indices.
ct=[];pool={}
def mk(*a):
 if a not in pool:pool[a]=len(ct);ct.append(a)
 return pool[a]
def canon(ts):
 out=[]
 for t in ts:
  if t[0] in ('I','Q','R','E'):
   assert 0<=t[1]<len(out) and 0<=t[2]<len(out);out.append(mk(t[0],out[t[1]],out[t[2]]))
  else:out.append(mk(*t))
 return out
cm=canon(C['terms']);sm=canon(S['terms']);num=lambda n:mk('NUM',n);F=num(1)
i=lambda a,b:mk('I',a,b);q=lambda x,a:mk('Q',num(x),a);neg=lambda a:i(a,F)
def imp(j):assert ct[j][0]=='I';return ct[j][1:]
def conj(j):
 a,f=imp(j);assert f==F;a,nb=imp(a);b,f=imp(nb);assert f==F;return a,b
def allguard(j,x):
 t=ct[j];assert t[:2]==('Q',num(x));return imp(t[2])
def exists(j,x):
 a,f=imp(j);assert f==F;t=ct[a];assert t[:2]==('Q',num(x));b,f=imp(t[2]);assert f==F;return b
# Reach the component through its actual guards, including both coordinates of
# the output relation. No freestanding alias or merely alpha-equal root is used.
j=sm[S['roots']['X0Constant_X17']];roles={}
for x in (19,20,21):roles['D'+str(x)],j=allguard(j,x)
for label in ('WellY','PY','UY','ClassY','SingletonY'):roles[label],j=imp(j)
for x in (22,23):roles['D'+str(x)],j=conj(exists(j,x))
for label in ('Wellf','Pf','Uf','FunfXY'):roles[label],j=conj(j)
edge=j;dom,rest=allguard(edge,24);member,app=imp(rest);ec=sm[S['roots']['EmptyClass_X17']]
assert [edge,dom,member,app]==[sm[x] for x in (13437,34,13310,13434)]
targetempty=q(24,i(dom,neg(member)))
assert {k:cm[v] for k,v in C['definitions'].items()}=={'SourceEmptyClassX17':ec,'TargetEmptyClassAtMember24':targetempty,'ActualC2ConstantEdges':edge,'ActualC2Domain24':dom,'ActualC2ClassMember24':member,'ActualC2OutputApp':app}
r=C['templates'][-1];NAME='emptyClass17ImpliesActualC2ConstantEdges'
assert r['name']==NAME and C['roots']==[NAME] and not r['parameters'] and not r['guards'] and cm[r['output']]==i(ec,edge)
# A separately interned de Bruijn comparison checks the binding conversion,
# including repeated labels and a target label already bound in the source.
bt=[];bp={}
def bind(*a):
 if a not in bp:bp[a]=len(bt);bt.append(a)
 return bp[a]
@lru_cache(None)
def db(j,env=()):
 t=ct[j]
 if t[0]=='NUM':assert t[1]==1;return bind('F')
 if t[0]=='I':return bind('I',db(t[1],env),db(t[2],env))
 if t[0]=='Q':
  n=ct[t[1]];assert n[0]=='NUM';return bind('Q',db(t[2],(n[1],)+env))
 assert t[0]=='R'
 def var(k):
  n=ct[k];assert n[0]=='NUM';x=n[1];return bind('B',env.index(x)) if x in env else bind('V',x)
 return bind('R',var(t[1]),var(t[2]))
@lru_cache(None)
def fv(j):
 t=ct[j]
 if t[0]=='NUM':return frozenset()
 if t[0]=='I':return fv(t[1])|fv(t[2])
 if t[0]=='Q':return fv(t[2])-{ct[t[1]][1]}
 assert t[0]=='R';return frozenset(ct[k][1] for k in t[1:])
def bound(j):
 out=set();seen=set();todo=[j]
 while todo:
  k=todo.pop()
  if k in seen:continue
  seen.add(k);t=ct[k]
  if t[0]=='Q':out.add(ct[t[1]][1]);todo.append(t[2])
  elif t[0]=='I':todo.extend(t[1:])
 return out
assert db(ec)==db(targetempty) and fv(ec)==fv(targetempty)=={1,17} and fv(edge)=={1,17,19,22}
assert {19,24}<=bound(ec) and 24 not in fv(ec)
assert len(r['disequalities'])==62
for a,b in r['disequalities']:assert C['terms'][a][0]==C['terms'][b][0]=='NUM' and C['terms'][a][1]!=C['terms'][b][1]
assert all(z['rule'] in ('CALL','MP','GEN','SYM','H1') for z in r['proof'])
# The old independently reviewed native reader, not the producer's checker.
rp=H/'check-native-library-q218.py';RP='b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750';assert hashlib.sha256(rp.read_bytes()).hexdigest()==RP
body=[]
for node in ast.parse(rp.read_text()).body:
 if isinstance(node,ast.Assign) and isinstance(node.targets[0],ast.Tuple):break
 body.append(node)
env={'__file__':str(rp)};exec(compile(ast.Module(body=body,type_ignores=[]),str(rp),'exec'),env);replay=env['ns']['replay']
done,sizes,depths,counts=replay(C);assert len(done)==98
negative=[]
def reject(b,label):
 assert time.monotonic()-START<25
 try:replay(b)
 except (AssertionError,KeyError,IndexError,ValueError):negative.append(label)
 else:raise AssertionError(('corruption accepted',label))
for idx in (0,1,7,14,21,28,35,42,49,56,61):
 b=copy.deepcopy(C);del b['templates'][-1]['disequalities'][idx];reject(b,'removed_guard_'+str(idx))
for mode in ('drop_empty_premise','reverse_endpoint','wrong_GEN24_to19','bad_alpha_actual','open_HYP','unsupported_SUBST','forward_MP','self_CALL','point19_to18','output_graph22_to21'):
 b=copy.deepcopy(C);s=b['templates'][-1];ts=b['terms'];ix={tuple(t):j for j,t in enumerate(ts)}
 def term(*t):
  if t not in ix:ix[t]=len(ts);ts.append(list(t))
  return ix[t]
 if mode=='drop_empty_premise':s['output']=b['definitions']['ActualC2ConstantEdges']
 elif mode=='reverse_endpoint':s['output']=term('I',b['definitions']['ActualC2ConstantEdges'],b['definitions']['SourceEmptyClassX17'])
 elif mode=='wrong_GEN24_to19':next(x for x in s['proof'] if x['rule']=='GEN' and ts[x['args'][0]]==['NUM',24])['args'][0]=ix['NUM',19]
 elif mode=='bad_alpha_actual':
  rr=next(x for x in s['proof'] if x['rule']=='CALL' and x['args'][0]=='nativeAlphaLiftQuantifiedInputs');rr['args'][1][0]=ix['NUM',1]
 elif mode=='open_HYP':s['proof'][0]['rule']='HYP'
 elif mode=='unsupported_SUBST':s['proof'][0]['rule']='SUBST'
 elif mode=='forward_MP':
  j,rr=next((j,x) for j,x in enumerate(s['proof']) if x['rule']=='MP');rr['args'][0]=j
 elif mode=='self_CALL':next(x for x in s['proof'] if x['rule']=='CALL')['args'][0]=NAME
 else:
  old,new=(19,18) if mode=='point19_to18' else (22,21)
  @lru_cache(None)
  def free_replace(j):
   t=ts[j]
   if t[0]=='NUM':return j
   if t[0]=='I':return term('I',free_replace(t[1]),free_replace(t[2]))
   if t[0]=='Q':return j if ts[t[1]]==['NUM',old] else term('Q',t[1],free_replace(t[2]))
   assert t[0]=='R';return term('R',*[term('NUM',new) if ts[k]==['NUM',old] else k for k in t[1:]])
  newedge=free_replace(b['definitions']['ActualC2ConstantEdges']);assert newedge!=b['definitions']['ActualC2ConstantEdges']
  s['output']=term('I',b['definitions']['SourceEmptyClassX17'],newedge);s['proof'][s['endpoint']]['formula']=s['output']
 reject(b,mode)
assert time.monotonic()-START<25
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'INDEPENDENT_ACTUAL_C2_EDGE_PASS','certificate_sha256':CP,'source_sha256':SP,'parent_sha256':PP,'reader_sha256':RP,'checker_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'templates':len(done),'literal_parent_templates':97,'rows':len(r['proof']),'guards':len(r['disequalities']),'rules':dict(Counter(x['rule'] for x in r['proof'])),'source_roots':[284,13437],'source_component_path':'C2: AllD19/20/21, Well/P/U/Class/Singleton, ExD22/23, Well/P/U/Fun, final edge','source_empty_bound_labels':sorted(bound(ec)),'target_empty_bound_labels':sorted(bound(targetempty)),'debruijn_alpha_identity':True,'free_labels':sorted(fv(i(ec,edge))),'tree_nodes':sizes[NAME],'tree_depth':depths[NAME],'negative_controls':negative,'seconds':time.monotonic()-START,'scope':'Only exact EmptyClass17 to actual C2 constant-edge implication. No typed witness, Fun, entire C2/X0, kernel result or numeric resource update.'}
p=H/'native-actual-c2-constant-edge-independent-check.json';assert not p.exists();p.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report))
