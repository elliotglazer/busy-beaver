"""Independent modular composition source checks. No producer import or proof replay.
The generic macro binding diagnostics below are not expansion of concrete Delta.
The full mathematical source argument is in composition-review-v1.txt.
"""
from pathlib import Path
import difflib,hashlib,json,time
START=time.monotonic();HERE=Path(__file__).resolve().parent;W=HERE.parents[2]
B='lanes/integration/pra-proof-translation-technique-review/'
sha=lambda b:hashlib.sha256(b).hexdigest();pins={};negatives=[]
def read(p,h):
 b=(W/p).read_bytes();assert len(b)<3*1048576 and sha(b)==h;pins[p]={'sha256':h,'bytes':len(b)};return b

def run():
 old=read('lanes/integration/pra-ordinary-q-root-composition/root-composition-v1.txt','b6a26206e2f1a0294291b29568ab2ed4b56fdd084050a1a61d172a7b38366afd')
 root=read('lanes/integration/pra-ordinary-q-root-composition/root-composition-v2.txt','18e3962b46968b0e3499403d8358f9168927fc5ddad8605692aed11ef0d940fd')
 saved=read('lanes/integration/pra-ordinary-q-root-composition/packed-output-v2.diff','db5398629a6edc63d725cf44a1f27edaba32ff7c123c6c131d84d98de70bf06e')
 norm=lambda x:x.decode('utf-8-sig').replace('\r\n','\n')
 before='  AlphaEqR packets for its recorded bridges; return its selected literal-F root.\n'
 after='  AlphaEqR packets for its recorded bridges; return the packed native derivation\n  whose selected root has literal endpoint1, not a row index or formula code.\n'
 assert norm(old).count(before)==1 and norm(root)==norm(old).replace(before,after)
 assert norm(saved)==''.join(difflib.unified_diff(norm(old).splitlines(True),norm(root).splitlines(True),fromfile='root-composition-v1.txt',tofile='root-composition-v2.txt'))
 read('lanes/integration/pra-ordinary-q-functional-independent-review/functional-compiler-v2-review.txt','a9dead9c3ac318663b7ab8415cd1a507d5f799d8c2baadf4d14fb1977733678b')

 functional=read(B+'ordinary-q-functional-compiler/pra-ordinary-q-functional-compiler-v2.txt','96c79a673e3eceb0d0b44ce959868224065af3a6e824eddabac740babc39852a')
 binding=read(B+'ordinary-q-functional-compiler/canonical-supplier-binding-v2.txt','7135126741a062280af1e6cbccf5ec45e7d8c0e0df434ee6fc4eadb707e19572')
 read(B+'ordinary-q-fixed-suppliers/fixed-supplier-construction-v1.txt','a016eeef6e27ef61375944861415080e1f3f378d846995f975ebfba8340ce082')
 read(B+'ordinary-q-fixed-suppliers/reserve-hygiene-addendum-v1.txt','f74113a319fa32e4c0ee57c2a15294a2ebceb2789550689a7fd87b3e9655bf63')
 read(B+'ordinary-q-fixed-suppliers/functional-interface-addendum-v1.txt','4616288a7a7be4f0654d2b1f69d81f9c98d765364f2fc27a89fecda1351f2e75')
 read(B+'ordinary-q-functional-compiler/macro-expansion-convention-v2.txt','9a3d2a6a99e1f979ca8efaf1698a1e79035f896db02f753cf2d801fe96044fae')
 read('lanes/integration/pra-ordinary-q-suppliers-independent-review/review_v2.py','a1d62823bcf7559325a7499da2c00046c5a301b5a9851083cde66abc580254d2')
 read('lanes/integration/pra-ordinary-q-suppliers-independent-review/review-note.txt','5969945962cc54822febac7dd88fc5ce1842d766d43e11f0fc4a376a2c4307f6')
 registry=json.loads(read(B+'ordinary-q-fixed-suppliers/fixed-supplier-contracts-v2.json','186c8793ff89c473805b92426e8e02edc297f8ae331adee884063e93cc5f4836'))
 # Check exact finite index routing, rather than interpreting a success marker.
 names=['E0','E1','E2','E3','Z0','Z1','Z2','Z3']+[f'F{k}_{f}'for f in ['S','A','M']for k in range(4)]
 assert [x['name']for x in registry['graph_contracts']]==names
 expected=[('Graph',i)for i in range(20)]+[('EqQ',i)for i in range(6)]+[('Q',i)for i in range(7)]
 def supplier(j):
  assert type(j)is int and 0<=j<33
  return ('Graph',j)if j<20 else ('EqQ',j-20)if j<26 else ('Q',j-26)
 assert [supplier(j)for j in range(33)]==expected
 sigma=[x['formula']for x in registry['graph_contracts']]+[('tau_Wstar',x)for x in registry['original_EQ']]+[('tau_Wstar',x)for x in registry['original_Q']]
 assert len(sigma)==33 and len(registry['original_EQ'])==6 and len(registry['original_Q'])==7
 star={1,*range(3,15)}
 # Original records retained; source label0 becomes (3,4), not Zero or False.
 coords=lambda i:(2*i+3,2*i+4)
 assert coords(0)==(3,4) and all(1 not in coords(i)for i in range(8))
 # Three-plan probe collection. Finite-set example tests omissions; uniform PR
 # and freshness proof is separately in the mathematical review note.
 codeI=lambda a,b:2*(a+b)*(a+b+1)+4*b
 def choose(functional,fixed,discharge,bridges,requests):
  reserve={1}|set(functional)|set(fixed)|set(discharge)|set(bridges)
  for a,b in requests:
   assert a>0 and b>0;reserve|={a,b,codeI(a,b)+1,codeI(a,b)+3}
  assert all(type(n)is int and n>0 for n in reserve)
  return 1+max(reserve),reserve
 fp=set(range(1,42));sp={1,3,4,100};dp={1,301,302,500};bp={1,3,4,501,502};requests=[(3,4),(20,20)]
 probe,reserve=choose(fp,sp,dp,bp,requests)
 assert all(probe>n for n in reserve)and probe not in reserve
 # A fixed, locally nameless macro BODY is an input to this generic theorem.
 # It intentionally exercises parameter, row, support, shadowing and local Eq.
 # This diagnostic body is NOT the enormous concrete Delta definition.
 F=('F',);I=lambda a,b:('I',a,b);R=lambda a,b:('R',a,b);Eq=lambda a,b:('Eq',a,b)
 Neg=lambda a:I(a,F);And=lambda a,b:Neg(I(a,Neg(b)));Q=lambda v,a:('Q',v,a)
 Ex=lambda v,a:Neg(Q(v,Neg(a)));IFF=lambda a,b:And(I(a,b),I(b,a))
 def bound(n):return ('boundslot',n)
 a,r,c=('slot',0),('slot',1),('slot',2)
 Dom=lambda x:('Bind',I(R(a,bound(0)),R(x,bound(0))))
 # Real Dom prefix plus an arbitrary well-scoped body retaining all free slots.
 body=And(Dom(r),And(Dom(c),('Bind',I(Eq(r,bound(0)),('Bind',I(R(c,bound(1)),R(a,bound(0))))))))
 def instantiate(t,args,used):
  n=max(used)+1
  def operand(o,stack):
   if o[0]=='slot':return args[o[1]]
   assert o[0]=='boundslot'and o[1]<len(stack);return stack[o[1]]
  def go(t,stack):
   nonlocal n
   if t==F:return t
   if t[0]in('R','Eq'):return (t[0],operand(t[1],stack),operand(t[2],stack))
   if t[0]=='I':return I(go(t[1],stack),go(t[2],stack))
   assert t[0]=='Bind';v=n;n+=1;return Q(v,go(t[1],(v,)+stack))
  assert all(x>0 and x in used for x in args)
  return go(t,())
 def fv(t):
  if t==F:return set()
  if t[0]in('R','Eq'):return {t[1],t[2]}
  if t[0]=='I':return fv(t[1])|fv(t[2])
  assert t[0]=='Q';return fv(t[2])-{t[1]}
 def db(t,env=()):
  def ref(x):return ('bound',env.index(x))if x in env else ('free',x)
  if t==F:return t
  if t[0]in('R','Eq'):return(t[0],ref(t[1]),ref(t[2]))
  if t[0]=='I':return('I',db(t[1],env),db(t[2],env))
  assert t[0]=='Q';return('Q',db(t[2],(t[1],)+env))
 def labs(t):
  if t==F:return set()
  if t[0]in('R','Eq'):return {t[1],t[2]}
  if t[0]=='I':return labs(t[1])|labs(t[2])
  return {t[1]}|labs(t[2])
 def lower(t,q):
  if t==F:return t
  if t[0]=='R':return t
  if t[0]=='Eq':
   x,y=t[1:];return And(Q(q,IFF(R(x,q),R(y,q))),Q(q,IFF(R(q,x),R(q,y))))
  if t[0]=='I':return I(lower(t[1],q),lower(t[2],q))
  assert t[0]=='Q';return Q(t[1],lower(t[2],q))
 dr=instantiate(body,(1,3,4),star);ne=Ex(3,Ex(4,dr));assert fv(ne)=={1}
 model_comparisons=[]
 for i in [0,1,4,200]:
  row,support=coords(i);local=star|{row,support,999}
  di=instantiate(body,(1,row,support),local);nei=Ex(row,Ex(support,di))
  assert fv(di)=={1,row,support}and fv(nei)=={1}and db(ne)==db(nei)
  q=1+max(labs(ne)|labs(nei));assert q not in labs(ne)|labs(nei)
  assert db(lower(ne,q))==db(lower(nei,q))and fv(lower(nei,q))=={1}
  model_comparisons.append({'i':i,'row':row,'support':support,'q':q})
 # Exact selected-root consumption in a small proof-table model. This models
 # Join/MP interfaces only; it does not pretend placeholders are native axioms.
 def mp(major,minor,result):assert major==I(minor,result);return result
 def bridge_use(old,arrow,new):assert arrow==I(old,new);return mp(arrow,old,new)
 nei=Ex(403,Ex(404,instantiate(body,(1,403,404),star|{403,404,999})))
 assert bridge_use(ne,I(ne,nei),nei)==nei
 def guard_model(vs):
  assert vs==sorted(set(vs));domains={i:instantiate(body,(1,*coords(i)),star|set(sum([list(coords(j))for j in vs],[])))for i in vs}
  def conj(ds):
   if not ds:return I(F,F)
   z=ds[-1]
   for d in reversed(ds[:-1]):z=And(d,z)
   return z
  current=I(conj([domains[i]for i in vs]),F)
  if not vs:return mp(current,I(F,F),F)
  for k,i in enumerate(vs):
   remaining=[domains[j]for j in vs[k+1:]];C=I(conj(remaining),F)if remaining else F
   row,support=coords(i);assert row not in fv(C)and support not in fv(C)
   # Curry then proven ExElim at support, followed by row.
   ne_i=Ex(row,Ex(support,domains[i]));assert db(ne_i)==db(ne)
   current=mp(I(ne_i,C),bridge_use(ne,I(ne,ne_i),ne_i),C)
  assert current==F;return current
 for vs in [[],[0],[0,1,200]]:assert guard_model(vs)==F
 def reject(label,f):
  try:f()
  except(AssertionError,KeyError,ValueError):negatives.append(label);return
  raise AssertionError('corruption accepted: '+label)
 def same(a,b):assert a==b
 def fresh(q,rs):assert q>max(rs)
 reject('NE passed as an original fixed row',lambda:supplier(33))
 reject('EQ and Q supplier ranges swapped',lambda:same(supplier(26),('EqQ',0)))
 reject('functional-only probe maximum',lambda:fresh(1+max(fp),reserve))
 reject('discharge-only labels omitted',lambda:fresh(500,{501,502}))
 reject('native computed binder omitted',lambda:fresh(codeI(20,20)+1,reserve))
 reject('coordinate pair order exchanged',lambda:same(db(ne),db(Ex(4,Ex(3,dr)))))
 bad=Ex(3,Ex(4,instantiate(body,(2,3,4),star|{2})))
 reject('free parameter changed',lambda:same(db(ne),db(bad)))
 reject('row coordinate left free',lambda:same(db(ne),db(Ex(4,dr))))
 reject('NE bridge consumed backward',lambda:bridge_use(ne,I(nei,ne),nei))
 reject('selected wrong supplier endpoint',lambda:mp(I(nei,F),ne,F))
 reject('nonliteral false conclusion',lambda:same(guard_model([0]),('F',2)))
 reject('original guard order changed',lambda:guard_model([1,0]))
 assert time.monotonic()-START<24
 return {'status':'INDEPENDENT_MODULAR_COMPOSITION_SOURCE_REVIEW_PASS','reviewed_root_sha256':'18e3962b46968b0e3499403d8358f9168927fc5ddad8605692aed11ef0d940fd','fixed_root_count':33,'NE_separate':True,'supplier_index_map':expected,'canonical_reserve':sorted(star),'three_plan_probe_diagnostic':{'q':probe,'reserve_max':max(reserve)},'generic_binding_diagnostics':model_comparisons,'negative_controls':negatives,'inputs':pins,'runtime_seconds':time.monotonic()-START,'scope':'Manual mathematical composition audit with compact index/guard/binding interface diagnostics. Generic macro body is a diagnostic, not expanded concrete Delta. No producer helpers, expanded packets, native replay, kernel build or machine result. Functional v2 and fixed supplier v2 contracts are the exact component results consumed; separate component audit status is reported in the prose review.'}
if __name__=='__main__':
 p=HERE/'composition-receipt-v2.json';assert not p.exists();d=run();d['reviewer_sha256']=sha(Path(__file__).read_bytes());p.write_text(json.dumps(d,indent=2)+'\n',encoding='utf-8');print(json.dumps({'status':d['status'],'runtime_seconds':d['runtime_seconds'],'negative_controls':len(negatives),'reviewer_sha256':d['reviewer_sha256'],'receipt_sha256':sha(p.read_bytes())}))