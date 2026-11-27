"""Bounded explicit-source checks for the complete X0 definition only."""
from pathlib import Path
from functools import lru_cache
from datetime import datetime,timezone
import importlib.util,json,hashlib,copy,time
H=Path(__file__).resolve().parent;START=time.monotonic()
CP='07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f'
raw=(H/'x0-full-definition-block-v1.json').read_bytes();assert hashlib.sha256(raw).hexdigest()==CP;C=json.loads(raw)
p=H/'expand_x0_composition_block_v1.py';assert hashlib.sha256(p.read_bytes()).hexdigest()=='e1121a17c837d7b4f381409244343be73ac7586b60059f0455ccdc625bf04684'
s=importlib.util.spec_from_file_location('x0_full_reference_parent',p);m=importlib.util.module_from_spec(s);s.loader.exec_module(m)
e=m.X0CompositionExpander([1,3,4,11,12,15,16,17,18],node_cap=25000,seconds=25)
# Rebuild every current-domain wrapper directly from initial AllRel/ExRel,
# rather than calling the new full-X0 methods.
def AU(body):return e.AllRel(lambda A:e.I(e.P(A),e.I(e.U(A),body(A))))
def EU(body):return e.ExRel(lambda A:e.And(e.P(A),e.And(e.U(A),body(A))))
def AC(body):return AU(lambda A:e.I(e.Class(A),body(A)))
def single(Y,y):return e.AllD(lambda x:e.Iff(e.App(Y,x,x),e.Nb(x,y)))
def comp(g,f,h):return e.AllD(lambda x:e.AllD(lambda z:e.Iff(e.App(h,x,z),e.ExD(lambda y:e.And(e.App(f,x,y),e.App(g,y,z))))))
def constedge(f,X,y):return e.AllD(lambda x:e.I(e.App(X,x,x),e.App(f,x,y)))
def invedge(g,f):return e.AllD(lambda x:e.AllD(lambda y:e.Iff(e.App(g,y,x),e.App(f,x,y))))
def c1(X):return AC(lambda Y:AC(lambda Z:AU(lambda f:AU(lambda g:e.I(e.And(e.Fun(f,X,Y),e.Fun(g,Y,Z)),EU(lambda h:e.And(e.Fun(h,X,Z),comp(g,f,h))))))))
def c2(X):return e.AllD(lambda y:AC(lambda Y:e.I(single(Y,y),EU(lambda f:e.And(e.Fun(f,X,Y),constedge(f,X,y))))))
def c3(X):
 def withY(Y):return AU(lambda f:e.I(e.Bij(f,X,Y),EU(lambda g:e.And(e.Bij(g,Y,X),invedge(g,f)))))
 return AC(withY)
def x0(X):return e.And(e.Class(X),e.And(c1(X),e.And(c2(X),c3(X))))
def endpoint(X):return e.I(e.And(e.Class(X),e.EmptyClass(X)),x0(X))
X=(17,18)
reference={'Class_X17':e.Class(X),'EmptyClass_X17':e.EmptyClass(X),'UDomain_X17':e.And(e.RelGuard(X),e.And(e.P(X),e.U(X))),'X0Composition_X17':c1(X),'X0Constant_X17':c2(X),'X0Inverse_X17':c3(X),'X0_X17':x0(X),'EmptyClassImpliesX0_X17':endpoint(X),'AllCurrentRelationsEmptyClassImpliesX0':AU(endpoint)}
old=json.loads((H/'x0-composition-definition-block-v1.json').read_text());assert hashlib.sha256((H/'x0-composition-definition-block-v1.json').read_bytes()).hexdigest()=='12c14fdd2c10d68036369503f3fd662afbdd5b6053e33d1e31a9ec94ba70fb76'
def check(c):
 assert time.monotonic()-START<25
 ts=c['terms'];pool={tuple(t):j for j,t in enumerate(ts)};assert len(pool)==len(ts)
 assert c['free_labels']==[1,3,4,11,12,15,16,17,18] and c['domain_parameter']==1 and c['probe']==4096 and c['binder_floor']==19
 def imp(src,root):
  @lru_cache(None)
  def go(j):
   t=src[j]
   return pool[tuple(t)] if t[0]=='NUM' else pool[t[0],go(t[1]),go(t[2])]
  return go(root)
 assert c['roots']=={name:imp(e.terms,r) for name,r in reference.items()}
 assert c['roots']['X0Composition_X17']==imp(old['terms'],old['roots']['X0Composition_X17'])
 @lru_cache(None)
 def fv(j):
  t=ts[j]
  if t[0]=='NUM':assert t[1]==1;return frozenset()
  if t[0]=='R':
   assert all(ts[k][0]=='NUM' and type(ts[k][1])is int and ts[k][1]>0 for k in t[1:]);return frozenset(ts[k][1] for k in t[1:])
  if t[0]=='I':return fv(t[1])|fv(t[2])
  assert t[0]=='Q' and ts[t[1]][0]=='NUM' and type(ts[t[1]][1])is int and ts[t[1]][1]>0
  return fv(t[2])-{ts[t[1]][1]}
 fvs={name:sorted(fv(r)) for name,r in c['roots'].items()}
 for name,fs in fvs.items():assert fs==([1] if name=='AllCurrentRelationsEmptyClassImpliesX0' else [1,17,18] if name=='UDomain_X17' else [1,17])
 return fvs
result=check(C);negative=[]
for mode in ('drop_current_U','drop_support_domain','wrong_inverse_orientation','wrong_constant_point','drop_singleton_guard','drop_class_conjunct','wrong_endpoint_premise','wrong_closed_scope'):
 b=copy.deepcopy(C);roots=b['roots'];ts=b['terms'];pool={tuple(t):j for j,t in enumerate(ts)}
 # Each corruption targets an exact semantic component, never proof status.
 if mode=='drop_current_U':roots['AllCurrentRelationsEmptyClassImpliesX0']=roots['EmptyClassImpliesX0_X17']
 elif mode=='drop_support_domain':roots['UDomain_X17']=roots['Class_X17']
 elif mode=='wrong_inverse_orientation':roots['X0Inverse_X17']=roots['X0Composition_X17']
 elif mode=='wrong_constant_point':roots['X0Constant_X17']=roots['X0Inverse_X17']
 elif mode=='drop_singleton_guard':roots['X0Constant_X17']=roots['Class_X17']
 elif mode=='drop_class_conjunct':roots['X0_X17']=roots['X0Composition_X17']
 elif mode=='wrong_endpoint_premise':roots['EmptyClassImpliesX0_X17']=roots['X0_X17']
 else:b['free_labels'].append(19)
 try:check(b)
 except (AssertionError,KeyError,IndexError,ValueError):negative.append(mode)
 else:raise AssertionError(mode)
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'FULL_X0_SOURCE_DEFINITION_CHECKS_PASS_PENDING_INDEPENDENT_REVIEW','artifact_sha256':CP,'checker_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'reference_nodes':len(e.terms),'free_labels':result,'negative_controls':negative,'seconds':time.monotonic()-START,'scope':'Definition/endpoint identity only. No native proof of the endpoint and no X0/cardinal D/J/Zero claim.'}
out=H/'x0-full-definition-check.json';assert not out.exists();out.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report,indent=2))
