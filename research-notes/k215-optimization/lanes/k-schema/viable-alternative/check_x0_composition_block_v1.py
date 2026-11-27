"""Source-shape and binding check for one X0 composition definition slice."""
from pathlib import Path
from datetime import datetime,timezone
from functools import lru_cache
import hashlib,json,ast,importlib.util,copy
H=Path(__file__).resolve().parent
p=H/'validated_pu_expander_v1.py';s=importlib.util.spec_from_file_location('base_for_x0_check',p);m=importlib.util.module_from_spec(s);s.loader.exec_module(m)
raw=(H/'x0-composition-definition-block-v1.json').read_bytes();CP='12c14fdd2c10d68036369503f3fd662afbdd5b6053e33d1e31a9ec94ba70fb76';assert hashlib.sha256(raw).hexdigest()==CP;C=json.loads(raw)
old=H/'check_supported_definition_block_v1.py';env={'lru_cache':lru_cache,'interner':{}};tree=ast.parse(old.read_text());exec(compile(ast.Module(body=[n for n in tree.body if isinstance(n,ast.FunctionDef) and n.name in ('intern','reader')],type_ignores=[]),str(old),'exec'),env)
e=m.ValidatedPUExpander(list(range(1,40)),probe=8192,node_cap=25000,seconds=10)
def check(c):
 ts=c['terms'];ca,fv=env['reader'](ts);ce,_=env['reader'](e.terms);F=next(i for i,t in enumerate(ts) if t==['NUM',1])
 def same(actual,expected):assert ca(actual)==ce(expected)
 def imp(t):assert ts[t][0]=='I';return ts[t][1:]
 def neg(t):a,b=imp(t);assert b==F;return a
 def conj(t):a,nb=imp(neg(t));return a,neg(nb)
 def allD(t):
  assert ts[t][0]=='Q';label=ts[ts[t][1]];assert label[0]=='NUM';x=label[1];dom,body=imp(ts[t][2]);same(dom,e.D(x));return x,body
 def exD(t):
  q=neg(t);assert ts[q][0]=='Q';label=ts[ts[q][1]];assert label[0]=='NUM';x=label[1];dom,body=conj(neg(ts[q][2]));same(dom,e.D(x));return x,body
 def allU(t,cl=False):
  r,t=allD(t);s,t=allD(t);A=(r,s)
  for expected in (e.Well(A),e.P(A),e.U(A)):
   guard,t=imp(t);same(guard,expected)
  if cl:guard,t=imp(t);same(guard,e.Class(A))
  return A,t
 def exU(t):
  r,t=exD(t);s,t=exD(t);A=(r,s)
  for expected in (e.Well(A),e.P(A),e.U(A)):
   guard,t=conj(t);same(guard,expected)
  return A,t
 root=c['roots']['X0Composition_X17'];Y,t=allU(root,True);Z,t=allU(t,True);f,t=allU(t);g,t=allU(t)
 premise,conclusion=imp(t);p1,p2=conj(premise);X=(17,18)
 same(p1,e.Fun(f,X,Y));same(p2,e.Fun(g,Y,Z))
 h,body=exU(conclusion);b1,b2=conj(body);same(b1,e.Fun(h,X,Z))
 compose=lambda G,F,H:e.AllD(lambda x:e.AllD(lambda z:e.Iff(e.App(H,x,z),e.ExD(lambda y:e.And(e.App(F,x,y),e.App(G,y,z))))))
 same(b2,compose(g,f,h));same(c['roots']['Compose_g11_f3_h15'],compose((11,12),(3,4),(15,16)))
 roles=(*Y,*Z,*f,*g,*h);assert len(set(roles))==10 and min(roles)>18 and max(roles)<4096
 assert fv(root)=={1,17};assert fv(c['roots']['Compose_g11_f3_h15'])=={1,3,11,15}
 return {'Y':Y,'Z':Z,'f':f,'g':g,'h':h,'X':X,'X0_free_labels':[1,17],'Compose_free_labels':[1,3,11,15]}
result=check(C)
# Mutations of the saved root exercise real guard and role checks.
negative=[]
for mode in ('drop_first_P','drop_first_U','drop_class_Y','swap_functions','drop_witness_U'):
 b=copy.deepcopy(C);ts=b['terms'];root=b['roots']['X0Composition_X17']
 def imp(t):assert ts[t][0]=='I';return ts[t][1:]
 def follow_allD(t):return imp(ts[t][2])[1]
 t=follow_allD(follow_allD(root));well=t;pnode=imp(t)[1];unode=imp(pnode)[1];clnode=imp(unode)[1]
 if mode=='drop_first_P':ts[well][2]=imp(pnode)[1]
 elif mode=='drop_first_U':ts[pnode][2]=imp(unode)[1]
 elif mode=='drop_class_Y':ts[unode][2]=imp(clnode)[1]
 elif mode=='swap_functions':
  # Alter the first input graph occurrence while preserving acyclic topology.
  candidates=[j for j,x in enumerate(ts) if x[0]=='R' and ts[x[1]]==['NUM',23]]
  j=candidates[-1];ts[j][1]=next(i for i,x in enumerate(ts[:j]) if x==['NUM',25])
 else:
  # Find the U guard under witness27/28 by decoding duals and conjunctions.
  F=next(i for i,x in enumerate(ts) if x==['NUM',1])
  def neg(t):a,z=imp(t);assert z==F;return a
  def conj(t):a,nb=imp(neg(t));return a,neg(nb)
  def exbody(t):q=neg(t);return conj(neg(ts[q][2]))[1]
  t=imp(clnode)[1]
  for cl in (True,False,False):
   t=follow_allD(follow_allD(t))
   for _ in range(3):t=imp(t)[1]
   if cl:t=imp(t)[1]
  # t is innermost implication after four universal relation pairs.
  conclusion=imp(t)[1];x=exbody(exbody(conclusion))
  wbody=conj(x)[1];ubody=conj(wbody)[1];newbody=conj(ubody)[1]
  # Replace P's nested U conjunct by its body.
  nn=neg(wbody);a,nb=imp(nn);neg_holder=nb;ts[neg_holder][1]=newbody
 try:check(b)
 except (AssertionError,KeyError,IndexError,ValueError):negative.append(mode)
 else:raise AssertionError(mode)
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'X0_COMPOSITION_DEFINITION_SHAPE_PASS','artifact_sha256':CP,'checker_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'nodes':len(C['terms']),'roles':result,'negative_controls':negative,'scope':'Definition/source binding check only; no proof of composition closure, X0, D, J or E0.'}
out=H/'x0-composition-definition-check.json';assert not out.exists();out.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report,indent=2))
