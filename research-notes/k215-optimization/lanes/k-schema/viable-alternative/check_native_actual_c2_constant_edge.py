"""Exact source-C2 consumer checks and bounded native negative controls."""
from pathlib import Path
from functools import lru_cache
from collections import Counter
from datetime import datetime,timezone
import json,hashlib,copy,time
START=time.monotonic();H=Path(__file__).resolve().parent
CP='43f098ccbdcb3c953378f98e4120c9be92340cec309fa4d7d20234ac7afc8688';PP='65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c';SP='07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f'
def load(p,pin):
 raw=p.read_bytes();assert hashlib.sha256(raw).hexdigest()==pin;return json.loads(raw)
C=load(H/'native-actual-c2-constant-edge-certificate.json',CP);P=load(H/'native-neighborhood-probe-change-certificate.json',PP);S=load(H/'x0-full-definition-block-v1.json',SP)
reader=H/'review_native_empty_relation_steps.py';assert hashlib.sha256(reader.read_bytes()).hexdigest()=='c4058807e8ae9eb19d45662e52bc4e8b84bca72ec5fa000e96040c2893cca9d1'
env={'__file__':str(reader)};exec(compile(reader.read_text().split('SUBPIN=')[0],str(reader),'exec'),env);replay=env['ns']['replay']
def source_edges():
 st=S['terms'];F=next(i for i,t in enumerate(st) if t==['NUM',1])
 def implication(j):assert st[j][0]=='I';return st[j][1:]
 def allD(j,z):
  t=st[j];assert t[0]=='Q' and st[t[1]]==['NUM',z];return implication(t[2])
 def andparts(j):
  m,f=implication(j);assert f==F;a,nb=implication(m);b,f=implication(nb);assert f==F;return a,b
 def exists(j,z):
  q,f=implication(j);assert f==F;t=st[q];assert t[0]=='Q' and st[t[1]]==['NUM',z];b,f=implication(t[2]);assert f==F;return b
 j=S['roots']['X0Constant_X17'];guards={}
 for z in (19,20,21):guards['D'+str(z)],j=allD(j,z)
 for key in ('WellY','PY','UY','ClassY','SingletonY'):guards[key],j=implication(j)
 guards['D22'],j=andparts(exists(j,22));guards['D23'],j=andparts(exists(j,23))
 for key in ('Wellf','Pf','Uf','FunfXY'):guards[key],j=andparts(j)
 d,body=allD(j,24);x,app=implication(body)
 assert (j,d,x,app)==(13437,34,13310,13434)
 return j,d,x,app,guards
EDGE,DOM,XMEM,APP,ROLE_GUARDS=source_edges()
def check(c):
 assert time.monotonic()-START<25
 assert c['parent_certificate_sha256']==PP and c['templates'][:97]==P['templates'] and c['terms'][:len(P['terms'])]==P['terms'] and len(c['templates'])==98
 ts=c['terms'];pool={tuple(t):j for j,t in enumerate(ts)};I=lambda a,b:pool['I',a,b];N=lambda a:I(a,pool['NUM',1]);Q=lambda x,a:pool['Q',pool['NUM',x],a]
 @lru_cache(None)
 def imp(j):
  t=S['terms'][j];return pool[tuple(t)] if t[0]=='NUM' else pool[t[0],imp(t[1]),imp(t[2])]
 ec=imp(S['roots']['EmptyClass_X17']);edge,d,x,app=map(imp,(EDGE,DOM,XMEM,APP));targetempty=Q(24,I(d,N(x)))
 assert c['definitions']=={'SourceEmptyClassX17':ec,'TargetEmptyClassAtMember24':targetempty,'ActualC2ConstantEdges':edge,'ActualC2Domain24':d,'ActualC2ClassMember24':x,'ActualC2OutputApp':app}
 sc=c['templates'][-1];name='emptyClass17ImpliesActualC2ConstantEdges'
 assert c['roots']==[name] and sc['name']==name and sc['output']==I(ec,edge) and not(sc['parameters'] or sc['guards'])
 @lru_cache(None)
 def fv(j):
  t=ts[j]
  if t[0]=='NUM':assert t[1]==1;return frozenset()
  if t[0]=='I':return fv(t[1])|fv(t[2])
  if t[0]=='R':return frozenset(ts[k][1] for k in t[1:])
  assert t[0]=='Q';return fv(t[2])-{ts[t[1]][1]}
 def bound(j):
  todo=[j];seen=set();out=set()
  while todo:
   k=todo.pop()
   if k in seen:continue
   seen.add(k);t=ts[k]
   if t[0]=='Q':out.add(ts[t[1]][1]);todo.append(t[2])
   elif t[0]=='I':todo.extend(t[1:])
  return out
 assert fv(ec)==fv(targetempty)=={1,17} and fv(edge)==fv(sc['output'])=={1,17,19,22}
 assert 19 in bound(ec) and 24 in bound(ec) and 24 not in fv(ec)
 guards=[]
 for a,b in sc['disequalities']:
  assert ts[a][0]==ts[b][0]=='NUM' and type(ts[a][1])is int and type(ts[b][1])is int and ts[a][1]!=ts[b][1]
  guards.append(tuple(sorted((ts[a][1],ts[b][1]))))
 assert len(guards)==len(set(guards))==62
 assert all(r['rule'] not in ('HYP','GATE','CODE_ALIAS_R00') for r in sc['proof'])
 done,sizes,depths,counts=replay(c)
 return {'templates':len(done),'terms':len(ts),'source_constant_edges_root':EDGE,'source_roles':ROLE_GUARDS,'source_binders':sorted(bound(ec)),'target_binders':sorted(bound(targetempty)),'free_labels':sorted(fv(sc['output'])),'guards':sorted(guards),'rows':len(sc['proof']),'rules':dict(Counter(r['rule'] for r in sc['proof'])),'tree_nodes':sizes[name],'tree_depth':depths[name]}
result=check(C);negative=[]
for mode in ('drop_empty_premise','wrong_source_class','wrong_target_member','wrong_graph_app','wrong_point_label','wrong_GEN','open_HYP','self_MP'):
 b=copy.deepcopy(C);ts=b['terms'];pool={tuple(t):j for j,t in enumerate(ts)};sc=b['templates'][-1];d=b['definitions']
 if mode=='drop_empty_premise':sc['output']=d['ActualC2ConstantEdges']
 elif mode=='wrong_source_class':d['SourceEmptyClassX17']=d['TargetEmptyClassAtMember24']
 elif mode=='wrong_target_member':d['ActualC2Domain24']=d['ActualC2ClassMember24']
 elif mode=='wrong_graph_app':d['ActualC2OutputApp']=d['ActualC2ClassMember24']
 elif mode=='wrong_point_label':ts[pool['NUM',22]]=['NUM',21]
 elif mode=='wrong_GEN':next(r for r in sc['proof'] if r['rule']=='GEN' and r['args'][0]==pool['NUM',24])['args'][0]=pool['NUM',19]
 elif mode=='open_HYP':sc['proof'][0]['rule']='HYP'
 else:
  j,r=next((j,r) for j,r in enumerate(sc['proof']) if r['rule']=='MP');r['args'][0]=j
 try:check(b)
 except (AssertionError,KeyError,IndexError,ValueError):negative.append(mode)
 else:raise AssertionError(mode)
for idx in (0,1,7,14,21,28,35,42,49,56,61):
 b=copy.deepcopy(C);del b['templates'][-1]['disequalities'][idx]
 try:replay(b)
 except (AssertionError,KeyError,IndexError,ValueError):negative.append('missing_guard_'+str(idx))
 else:raise AssertionError(idx)
assert time.monotonic()-START<25
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'ACTUAL_C2_CONSTANT_EDGE_LOCAL_CHECKS_PASS','certificate_sha256':CP,'source_sha256':SP,'checker_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'result':result,'negative_controls':negative,'seconds':time.monotonic()-START,'scope':'Exact empty-class to C2 constant-edge implication only. No singleton premise, Fun proof, typed witness or whole X0 theorem.'}
out=H/'native-actual-c2-constant-edge-check.json';assert not out.exists();out.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps({'status':report['status'],'rows':result['rows'],'guards':len(result['guards']),'negative_controls':len(negative),'seconds':report['seconds'],'rules':result['rules']},indent=2))
