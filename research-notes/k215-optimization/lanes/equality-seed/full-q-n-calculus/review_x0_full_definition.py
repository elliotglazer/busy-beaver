from pathlib import Path
from functools import lru_cache
from datetime import datetime,timezone
import importlib.util,json,hashlib,copy,time
START=time.monotonic();ROOT=Path(r'C:\Users\glaze\Documents\Codex\2026-11-12\k215-optimization');H=ROOT/'lanes/equality-seed/full-q-n-calculus';T=ROOT/'lanes/k-schema/viable-alternative'
pins={'x0-full-definition-block-v1.json':'07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f','expand_x0_full_block_v1.py':'c00611d08bc87656ecd7a79ac6c8d4e04d89267495a768bd02029d94344cd5cb','x0-full-definition-assembly-interface.txt':'a7de18a40b421f95064fac68e3028c76d6edd7233929722c8e43605ee4e0a8f1','validated_pu_expander_v1.py':'deb3625cccbf682e29fadac1601ed9be4d0fed5377975e68426a135139f7ae04','x0-composition-definition-block-v1.json':'12c14fdd2c10d68036369503f3fd662afbdd5b6053e33d1e31a9ec94ba70fb76'}
for f,p in pins.items():assert hashlib.sha256((T/f).read_bytes()).hexdigest()==p
source_dir=ROOT/'lanes/equality-seed/full-q/concrete-interpretation'
meaning_pins={'arithmetic-formulas.txt':'3eb5c54edeb7bbf70601c9749cb4227bdd510388d40481be2f153fd16746f5bd','supported-relations.txt':'cbf348431188c84554d5f0173ca67d45a7a75dc19e11e9bd219273c6609064f6','finite-comprehension-list.txt':'3782eb6fa0d7e0ec0e5dd0228e0bba1a9cb1cc980dd52c7c78ba743f4161f528'}
for f,sha in meaning_pins.items():assert hashlib.sha256((source_dir/f).read_bytes()).hexdigest()==sha
C=json.loads((T/'x0-full-definition-block-v1.json').read_text())
p=T/'validated_pu_expander_v1.py';sp=importlib.util.spec_from_file_location('independent_x0_pu_base',p);m=importlib.util.module_from_spec(sp);sp.loader.exec_module(m)
e=m.ValidatedPUExpander([1,3,4,11,12,15,16,17,18],node_cap=25000,depth_cap=128,seconds=25)
# Build from the accepted pre-X0 base. No new X0 expander/checker is imported.
roles={}
def AU(body):return e.AllRel(lambda R:e.I(e.P(R),e.I(e.U(R),body(R))))
def EU(body):return e.ExRel(lambda R:e.And(e.P(R),e.And(e.U(R),body(R))))
def AC(body):return AU(lambda R:e.I(e.Class(R),body(R)))
def mark(k,R):roles[k]=R;return R
def compose(g,f,h):return e.AllD(lambda x:e.AllD(lambda z:e.Iff(e.App(h,x,z),e.ExD(lambda y:e.And(e.App(f,x,y),e.App(g,y,z))))))
def comp1(X):
 def Y(Y):
  mark('C1.Y',Y)
  def Z(Z):
   mark('C1.Z',Z)
   def f(f):
    mark('C1.f',f)
    def g(g):
     mark('C1.g',g)
     return e.I(e.And(e.Fun(f,X,Y),e.Fun(g,Y,Z)),EU(lambda h:e.And(e.Fun(mark('C1.h',h),X,Z),compose(g,f,h))))
    return AU(g)
   return AU(f)
  return AC(Z)
 return AC(Y)
def singleton(Y,y):return e.AllD(lambda z:e.Iff(e.App(Y,z,z),e.Nb(z,y)))
def constedge(f,X,y):return e.AllD(lambda x:e.I(e.App(X,x,x),e.App(f,x,y)))
def comp2(X):
 def point(y):
  mark('C2.point',y)
  def Y(Y):
   mark('C2.Y',Y)
   return e.I(singleton(Y,y),EU(lambda f:e.And(e.Fun(mark('C2.f',f),X,Y),constedge(f,X,y))))
  return AC(Y)
 return e.AllD(point)
def inverse(g,f):return e.AllD(lambda x:e.AllD(lambda y:e.Iff(e.App(g,y,x),e.App(f,x,y))))
def comp3(X):
 def Y(Y):
  mark('C3.Y',Y)
  def f(f):
   mark('C3.f',f)
   return e.I(e.Bij(f,X,Y),EU(lambda g:e.And(e.Bij(mark('C3.g',g),Y,X),inverse(g,f))))
  return AU(f)
 return AC(Y)
def X0(X):return e.And(e.Class(X),e.And(comp1(X),e.And(comp2(X),comp3(X))))
def endpoint(X):return e.I(e.And(e.Class(X),e.EmptyClass(X)),X0(X))
X=(17,18)
ref={'Class_X17':e.Class(X),'EmptyClass_X17':e.EmptyClass(X),'UDomain_X17':e.And(e.RelGuard(X),e.And(e.P(X),e.U(X))),'X0Composition_X17':comp1(X),'X0Constant_X17':comp2(X),'X0Inverse_X17':comp3(X),'X0_X17':X0(X),'EmptyClassImpliesX0_X17':endpoint(X)}
openroles=copy.deepcopy(roles);ref['AllCurrentRelationsEmptyClassImpliesX0']=AU(endpoint)
assert openroles=={'C1.Y':(19,20),'C1.Z':(21,22),'C1.f':(23,24),'C1.g':(25,26),'C1.h':(27,28),'C2.point':19,'C2.Y':(20,21),'C2.f':(22,23),'C3.Y':(19,20),'C3.f':(21,22),'C3.g':(23,24)}
def canonical(ts,pool):
 result=[];seen=set()
 for i,t in enumerate(ts):
  assert isinstance(t,list) and t[0] in ('NUM','R','I','Q')
  assert tuple(t) not in seen;seen.add(tuple(t))
  if t[0]=='NUM':assert len(t)==2 and type(t[1])is int and t[1]>0;k=tuple(t)
  else:
   assert len(t)==3 and all(type(z)is int and 0<=z<i for z in t[1:])
   k=(t[0],result[t[1]],result[t[2]])
  if k not in pool:pool[k]=len(pool)
  result.append(pool[k])
 return result
def fv(ts,root):
 @lru_cache(None)
 def go(i):
  t=ts[i]
  if t[0]=='NUM':assert t[1]==1;return frozenset()
  if t[0]=='R':assert ts[t[1]][0]==ts[t[2]][0]=='NUM';return frozenset((ts[t[1]][1],ts[t[2]][1]))
  if t[0]=='I':return go(t[1])|go(t[2])
  assert ts[t[1]][0]=='NUM';return go(t[2])-{ts[t[1]][1]}
 return go(root)
pool={};canon_ref=canonical(e.terms,pool)
def check(c):
 assert c['format']=='positive-full-x0-definition-block-v1'
 assert c['free_labels']==[1,3,4,11,12,15,16,17,18] and c['probe']==4096 and c['binder_floor']==19 and c['domain_parameter']==1
 cc=canonical(c['terms'],pool)
 assert set(c['roots'])==set(ref)
 for k,r in ref.items():assert cc[c['roots'][k]]==canon_ref[r],k
 free={k:sorted(fv(c['terms'],r)) for k,r in c['roots'].items()}
 for k,vs in free.items():assert vs==([1] if k=='AllCurrentRelationsEmptyClassImpliesX0' else [1,17,18] if k=='UDomain_X17' else [1,17])
 return free
free=check(C)
old=json.loads((T/'x0-composition-definition-block-v1.json').read_text());oldcanon=canonical(old['terms'],pool);cc=canonical(C['terms'],pool)
assert oldcanon[old['roots']['X0Composition_X17']]==cc[C['roots']['X0Composition_X17']]
# Actual old witnesses are already independently audited; inspect their exact
# outer interface, same support body, and implication/existential structure.
wpins={'composition':('native-empty-source-typed-u-composition-certificate.json','e9215ffe5323431d63b80a01915a2b6bc904a9f2ac8994e7d7a7feba66756bca'),'constant':('native-empty-source-typed-u-constant-map-certificate.json','32968b6cfcc4972141ecd02636ae3c2d004b4a02dab300dca65abe5e38be700a'),'inverse':('native-empty-source-typed-u-inverse-certificate.json','f5b2bb840d39ae21fc4f3e67848bf4c143dc8c582f17c71d754aadf7493d0e0e')}
parentpath=ROOT/'review/q218-u-integration/native-empty-p-u-empty-class-certificate.json'
assert hashlib.sha256(parentpath.read_bytes()).hexdigest()=='9c1e379f18933c1f1c4ae94d2047a4f5d1d39422645748c7b92f307a015f58b4'
wparent=json.loads(parentpath.read_text())
interfaces={}
for kind,(f,sha) in wpins.items():
 p=ROOT/'review/q218-u-integration'/f;assert hashlib.sha256(p.read_bytes()).hexdigest()==sha
 w=json.loads(p.read_text());assert w['templates'][:120]==wparent['templates'] and w['terms'][:len(wparent['terms'])]==wparent['terms']
 ts=w['terms'];lookup={tuple(t):i for i,t in enumerate(ts)}
 F=lookup[('NUM',1)];n3=lookup[('NUM',3)];n14=lookup[('NUM',14)]
 def ex(x,A):return lookup[('I',lookup[('Q',x,lookup[('I',A,F)])],F)]
 def AND(a,b):return lookup[('I',lookup[('I',a,lookup[('I',b,F)])],F)]
 prefix={'composition':'Composition','constant':'Constant','inverse':'Inverse'}[kind]
 oi=w['definitions']['PUEmptyClass_support_body'];oldr=w['definitions']['PUEmptyClass_row_body']
 ni=w['definitions'][prefix+'_support_body'];nr=w['definitions'][prefix+'_row_body']
 def split(a):
  t=ts[a];assert t[0]=='I' and t[2]==F;t=ts[t[1]];nt=ts[t[2]];assert t[0]==nt[0]=='I' and nt[2]==F
  return t[1],nt[1]
 assert split(ni)[0]==oi
 d3,body=split(nr);assert body==ex(n14,ni) and split(oldr)[0]==d3
 root=next(s['output'] for s in w['templates'] if s['name']==w['roots'][0])
 assert ts[root][0]=='I' and ts[root][2]==ex(n3,nr)
 premise=ts[root][1]
 assert premise==w['definitions']['EmptyClass_X11'] if kind=='constant' else premise==w['definitions']['SourcePremise']
 interfaces[kind]={'sha256':sha,'free_labels':sorted(fv(ts,root)),'same_old_support_body':True}
# Meaningful well-formed variants rebuilt in the reference carrier.
def bad_inverse(X):
 def target(Y):
  def incoming(f):
   def outgoing(g):
    matrix=e.AllD(lambda x:e.AllD(lambda y:e.Iff(e.App(g,x,y),e.App(f,x,y))))
    return e.And(e.Bij(g,Y,X),matrix)
   return e.I(e.Bij(f,X,Y),EU(outgoing))
  return AU(incoming)
 return AC(target)
def bad_constant(X,drop_guard=False):
 def point(y):
  def target(Y):
   def outgoing(f):
    edges=constedge(f,X,y) if drop_guard else e.AllD(lambda x:e.I(e.App(X,x,x),e.App(f,x,x)))
    return e.And(e.Fun(f,X,Y),edges)
   body=EU(outgoing)
   return body if drop_guard else e.I(singleton(Y,y),body)
  return AC(target)
 return e.AllD(point)
badroots={
'drop_class_conjunct':('X0_X17',e.And(comp1(X),e.And(comp2(X),comp3(X)))),
'drop_class_premise':('EmptyClassImpliesX0_X17',e.I(e.EmptyClass(X),X0(X))),
'close_in_P_not_U':('AllCurrentRelationsEmptyClassImpliesX0',e.AllPRel(endpoint)),
'inverse_wrong_direction':('X0Inverse_X17',bad_inverse(X)),
'constant_wrong_point':('X0Constant_X17',bad_constant(X)),
'constant_no_singleton_guard':('X0Constant_X17',bad_constant(X,True))}
negative=[]
for name,(key,root) in badroots.items():
 bad=copy.deepcopy(C);ts=bad['terms'];ix={tuple(t):i for i,t in enumerate(ts)}
 @lru_cache(None)
 def imp(i):
  t=e.terms[i];k=tuple(t) if t[0]=='NUM' else (t[0],imp(t[1]),imp(t[2]))
  if k not in ix:ix[k]=len(ts);ts.append(list(k))
  return ix[k]
 bad['roots'][key]=imp(root)
 try:check(bad)
 except (AssertionError,KeyError,IndexError,ValueError):negative.append(name)
 else:raise AssertionError(name)
assert time.monotonic()-START<25 and len(e.terms)<25000
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'INDEPENDENT_DEFINITION_AND_INTERFACE_PASS','pins':pins,'meaning_pins':meaning_pins,'artifact_nodes':len(C['terms']),'independent_reference_nodes':len(e.terms),'root_free_labels':free,'outer_roles':openroles,'witness_interfaces':interfaces,'negative_controls':negative,'elapsed_seconds':time.monotonic()-START,'scope':'Exact complete X0 definition and endpoint identity, plus matching old typed-witness interfaces. No native compound conversion, existential projection, or assembled X0 theorem is inferred.'}
report['checker_sha256']=hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
out=Path(__file__).resolve().parent/'x0-full-definition-independent-check.json'
assert not out.exists();out.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report))

