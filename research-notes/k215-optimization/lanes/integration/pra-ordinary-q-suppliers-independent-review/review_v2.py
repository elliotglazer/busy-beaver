"""Independent source/contract checks for ordinary-Q fixed suppliers.
No producer helpers, native replay, expanded macro block, or numerical packets.
Mathematical proof review is in review-note.txt; these checks do not replace it.
"""
from pathlib import Path
from functools import lru_cache
import ast, copy, hashlib, json, time
START=time.monotonic(); HERE=Path(__file__).resolve().parent; W=HERE.parents[2]
BASE='lanes/integration/pra-proof-translation-technique-review/'
P=BASE+'ordinary-q-fixed-suppliers/'
sha=lambda x:hashlib.sha256(x).hexdigest()
inputs={};controls=[]
def budget(): assert time.monotonic()-START<24,'bounded source analysis'
def read(path,pin):
 b=(W/path).read_bytes();assert len(b)<3*1048576 and sha(b)==pin,(path,sha(b))
 inputs[path]={'sha256':pin,'bytes':len(b)};budget();return b
def js(path,pin):
 d=json.loads(read(path,pin));assert len(d.get('terms',[]))<50000;return d
def reject(name,fn):
 try:fn()
 except (AssertionError,ValueError,KeyError):controls.append(name);return
 raise AssertionError('accepted corruption '+name)
def eq(a,b):assert a==b

def run():
 hand=js(P+'handoff-v2.json','11a624cbe9355b7c0d8c2b49df0a84bd91cc80eef7ac2aef35d7200e1a3ba5bd')
 for name,e in hand['files'].items():assert len(read(P+name,e['sha256']))==e['bytes']
 reg=js(P+'fixed-supplier-contracts-v2.json','186c8793ff89c473805b92426e8e02edc297f8ae331adee884063e93cc5f4836')
 man=js(P+'source-manifest-v2.json','05fb7185fa25b00982a07c73865557d169f799d55890d4fdf0037ca27f47c2c4')
 src={}
 for k,e in man['sources'].items():
  b=read(e['path'],e['sha256']);assert len(b)==e['bytes'];src[k]=b
 # Mathematical sources, not prior receipt statuses, are the suppliers reviewed.
 assert man['construction_note']['sha256']=='a016eeef6e27ef61375944861415080e1f3f378d846995f975ebfba8340ce082'
 # Reconstruct all twenty contracts independently from E0..3,Z0..3,F0..3.
 M=lambda name,*xs:[name,*xs]
 I=lambda a,b:M('Imp',a,b)
 A=lambda a,b:M('And',a,b)
 D=lambda u:M('D',u)
 E=lambda u,v:M('E',u,v)
 Z=lambda u:M('Z',u)
 Ex=lambda u,a:M('ExTuple',u,a)
 All=lambda vs,a:M('AllTuples',vs,a)
 def ands(xs):
  if not xs:return I('F','F')
  z=xs[-1]
  for x in reversed(xs[:-1]):z=A(x,z)
  return z
 expected={
 'E0':All(['u','v'],I(E('u','v'),A(D('u'),D('v')))),
 'E1':All(['u'],I(D('u'),E('u','u'))),
 'E2':All(['u','v'],I(E('u','v'),E('v','u'))),
 'E3':All(['u','v','w'],I(E('u','v'),I(E('v','w'),E('u','w')))),
 'Z0':All(['u'],I(Z('u'),D('u'))), 'Z1':All([],Ex('u',Z('u'))),
 'Z2':All(['u','v'],I(Z('u'),I(Z('v'),E('u','v')))),
 'Z3':All(['u','v'],I(Z('u'),I(E('u','v'),Z('v'))))}
 for f,us,vs in [('S',['u'],['up']),('A',['u','v'],['up','vp']),('M',['u','v'],['up','vp'])]:
  g=lambda *xs:M(f,*xs)
  expected['F0_'+f]=All(us+['z'],I(g(*us,'z'),A(D('z'),ands([D(u)for u in us]))))
  expected['F1_'+f]=All(us,I(ands([D(u)for u in us]),Ex('z',g(*us,'z'))))
  expected['F2_'+f]=All(us+['z','w'],I(g(*us,'z'),I(g(*us,'w'),E('z','w'))))
  expected['F3_'+f]=All([p for pair in zip(us,vs) for p in pair]+['z','zp'],I(ands([E(u,v)for u,v in zip(us,vs)]),I(E('z','zp'),I(g(*us,'z'),g(*vs,'zp')))))
 actual={e['name']:e['formula']for e in reg['graph_contracts']}
 assert len(reg['graph_contracts'])==20 and actual==expected
 # Derive first-free-occurrence order independently from each displayed matrix.
 def first_free(t,blocked=frozenset()):
  if isinstance(t,str):return [] if t in blocked or t=='F' else [t]
  if t[0]=='ExTuple':return first_free(t[2],blocked|{t[1]})
  ans=[]
  for child in t[1:]:
   for label in first_free(child,blocked):
    if label not in ans:ans.append(label)
  return ans
 for item in reg['graph_contracts']:
  form=item['formula'];assert form[0]=='AllTuples' and form[1]==first_free(form[2])
 assert hand['canonical_reserve']==[1]+list(range(3,15))
 assert hand['fixed_function_name']=='FixedRealize(script,W,q), distinct from functional Realize(p,q,sigma)'
 read(BASE+'ordinary-q-functional-compiler/pra-ordinary-q-functional-compiler.txt','54f8359dcddcf751c5c1a25eff70eaa6409b9395b87c42b2aae0dd9a456bccc7')
 # Own literal original-Q constructors and expected axiom arrays.
 F=['f'];v=lambda i:['v',i];zero=['z'];s=lambda a:['s',a]
 plus=lambda a,b:['+',a,b];mul=lambda a,b:['*',a,b];e=lambda a,b:['e',a,b]
 imp=lambda a,b:['i',a,b];q=lambda x,a:['q',x,a];neg=lambda a:imp(a,F)
 ex=lambda x,a:neg(q(x,neg(a)))
 def close(vs,a):
  for x in reversed(vs):a=q(x,a)
  return a
 x,y,z,u=map(v,range(4))
 eqs=[close([0],e(x,x)),close([0,1],imp(e(x,y),e(y,x))),close([0,1,2],imp(e(x,y),imp(e(y,z),e(x,z)))),close([0,1],imp(e(x,y),e(s(x),s(y)))),close([0,1,2,3],imp(e(x,z),imp(e(y,u),e(plus(x,y),plus(z,u))))),close([0,1,2,3],imp(e(x,z),imp(e(y,u),e(mul(x,y),mul(z,u)))))]
 qs=[close([0],neg(e(s(x),zero))),close([0,1],imp(e(s(x),s(y)),e(x,y))),close([0],e(plus(x,zero),x)),close([0,1],e(plus(x,s(y)),s(plus(x,y)))),close([0],e(mul(x,zero),zero)),close([0,1],e(mul(x,s(y)),plus(mul(x,y),x))),close([0],imp(neg(e(x,zero)),ex(1,e(s(y),x))))]
 assert reg['original_EQ']==eqs and reg['original_Q']==qs
 # Parse just the actual original verifier's two expression arrays, using own constructors.
 # No producer/checker module executes or defines expected formulas.
 env={'x':x,'y':y,'z':z,'u':u,'Z':zero,'Eq':e,'I':imp,'Su':s,'Add':plus,'Mul':mul,'Not':neg,'Ex':ex,'close':close}
 def evalnode(t):
  if isinstance(t,ast.Constant):return t.value
  if isinstance(t,ast.Name):return env[t.id]
  if isinstance(t,(ast.List,ast.Tuple)):return [evalnode(k)for k in t.elts]
  if isinstance(t,ast.Call):assert isinstance(t.func,ast.Name) and not t.keywords;return env[t.func.id](*[evalnode(k)for k in t.args])
  raise AssertionError('unexpected original definition node')
 parsed={}
 for n in ast.parse(src['ORIGINAL'].decode('utf-8-sig')).body:
  if isinstance(n,ast.Assign)and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)and n.targets[0].id in ('EQ_AXIOMS','Q_AXIOMS'):parsed[n.targets[0].id]=evalnode(n.value)
 assert parsed=={'EQ_AXIOMS':eqs,'Q_AXIOMS':qs}
 # Read only exact native roots and explicit guard expressions; no forest replay.
 cadj=json.loads(src['CADJ_CERT']);irr=json.loads(src['IRR_CERT'])
 for d in [cadj,irr]:assert len(d['terms'])<50000 and d['source_pin']=='70cfd2c7fb18e49ac47d0e2ce9b578f4d3ef69943a8bad1efd72d167cea5ddfd'
 c=next(t for t in cadj['templates']if t['name']=='sourceNeighborhoodCadj')
 r=next(t for t in irr['templates']if t['name']=='nativeIrreflexivityPositiveLabel')
 assert len(cadj['templates'])==111 and len(irr['templates'])==98
 assert c['guards']==r['guards']==[]
 # Own structural term decoder. Numeric evaluation is confined to label slots.
 def decoded(d,t,args):
  vals=dict(zip(t['parameters'],args));terms=d['terms']
  @lru_cache(None)
  def lab(i):
   if i in vals:return vals[i]
   a=terms[i]
   if a[0]=='NUM':return a[1]
   assert a[0]in ('I','R','E','Q') and all(0<=j<i for j in a[1:])
   l,h=lab(a[1]),lab(a[2]);assert max(l.bit_length(),h.bit_length())<256
   if a[0]=='Q':l,h=h,l
   n=2*(l+h)*(l+h+1)+4*h
   return n+{'I':0,'R':1,'Q':2,'E':3}[a[0]]
  @lru_cache(None)
  def formula(i):
   a=terms[i]
   if a[0]=='NUM':assert a==['NUM',1];return ('F',)
   if a[0]=='I':return ('I',formula(a[1]),formula(a[2]))
   if a[0]=='Q':return ('Q',lab(a[1]),formula(a[2]))
   if a[0]=='R':return ('R',lab(a[1]),lab(a[2]))
   raise AssertionError('non-positive-R endpoint')
  return formula(t['output']),[(lab(a),lab(b))for a,b in t['disequalities']],formula.cache_info().currsize
 NF=('F',);NI=lambda a,b:('I',a,b);N=lambda a:NI(a,NF)
 NA=lambda a,b:N(NI(a,N(b)));NQ=lambda x,a:('Q',x,a);NR=lambda x,y:('R',x,y)
 NX=lambda x,a:N(NQ(x,N(a)));IFF=lambda a,b:NA(NI(a,b),NI(b,a))
 NB=lambda x,y,q:NA(NQ(q,IFF(NR(x,q),NR(y,q))),NQ(q,IFF(NR(q,x),NR(q,y))))
 codeI=lambda a,b:2*(a+b)*(a+b+1)+4*b
 b,carg,probe=3,4,300;uv=codeI(b,carg)+1;zv=uv+2
 n=NB(uv,carg,probe);p=NR(b,uv);rr=NR(zv,uv)
 rev=NA(NI(NI(p,n),rr),NI(rr,NI(p,n)))
 canonical=IFF(rr,NI(p,n))
 out,guards,nodes=decoded(cadj,c,[b,carg,probe])
 assert out==NX(zv,NQ(uv,rev))
 assert guards==[(uv,zv),(uv,carg),(probe,zv),(probe,carg),(probe,uv),(probe,b)]
 rout,rguards,rnodes=decoded(irr,r,[7]);assert rout==N(NR(7,7)) and rguards==[(7,0)]
 # Independent nearest-binder canonicalizer for these small statements.
 def db(t,stack=()):
  def ref(x):return ('bound',stack.index(x))if x in stack else ('free',x)
  if t[0]=='F':return t
  if t[0]=='R':return ('R',ref(t[1]),ref(t[2]))
  if t[0]=='I':return ('I',db(t[1],stack),db(t[2],stack))
  assert t[0]=='Q' and t[1]>0;return ('Q',db(t[2],(t[1],)+stack))
 swapped=NX(zv,NQ(uv,canonical))
 zz,uu=401,402
 wanted=NX(zz,NQ(uu,IFF(NR(zz,uu),NI(NR(b,uu),NB(uu,carg,probe)))))
 assert db(swapped)==db(wanted) and db(out)!=db(wanted)
 # Guard inequalities are proved in the review note. Samples only detect mistakes.
 samples=0
 def reserve_guard(a,b,q,labels):
  assert a>0 and b>0 and all(type(x)is int and x>0 for x in labels)
  u=codeI(a,b)+1;z=u+2
  assert u>a and u>b and z>u
  assert q>max(set(labels)|{a,b,u,z})
  assert len({u,z})==2 and q not in (a,b,u,z)
 for a in range(1,10):
  for b in range(1,10):
   z=codeI(a,b)+3;reserve_guard(a,b,z+1,{1,a,b});samples+=1
 # Registry dependency directions, source IDs, and exact discharge contract.
 done={'projection'}
 for entry in reg['programs']:
  assert entry['name']not in done and set(entry['earlier_programs'])<=done
  assert set(entry['source_ids'])<=set(man['sources']);done.add(entry['name'])
 assert {e['name']for e in reg['programs']}=={'SR','PU','CARD','EQBASE','ADD','MUL','ZERO','SUCCFUN','SUCCINJ','SUCCNZ','UNITS','SUCTOTAL','ADDREC','MULREC','CUT0','CUTS','CUTF'}
 assert all(set(e['program_dependencies'])<=done for e in reg['graph_contracts'])
 discharge={'guard_order':'increasing V, right-associated, no trailing True','empty_guard':['Imp','F','F'],'domain':'Dom_a(row) AND (Dom_a(support) AND Rel_a(Delta))','existential_order':['row','support'],'elimination_order':['support','row'],'native_endpoint':1,'parameter_assumption':None}
 assert reg['final_discharge']==discharge and reg['native_CADJ_requires_paid_conjunct_swap']is True
 assert reg['probe_includes_numeric_native_binders']==['E(a,b)','R(a,b)']
 # Small exact guard-tail model, using ONLY the separately reviewed macro FV contract.
 # This is deliberately not an expansion or proof of the enormous Delta macro.
 def coords(i):return 2*i+3,2*i+4
 def domain(i):return ('D',1,*coords(i))
 def fv(t):
  if t=='F':return set()
  if t[0]=='D':return set(t[1:])
  if t[0]=='I'or t[0]=='And':return fv(t[1])|fv(t[2])
  if t[0]=='Ex':return fv(t[2])-{t[1]}
  raise AssertionError('guard model tag')
 def conj(ds):
  if not ds:return ('I','F','F')
  a=ds[-1]
  for d in reversed(ds[:-1]):a=('And',d,a)
  return a
 def drop(vs):
  assert vs==sorted(set(vs)) and all(type(i)is int and i>=0 for i in vs)
  current=('I',conj([domain(i)for i in vs]),'F')
  if not vs:assert current==('I',('I','F','F'),'F');return 'F'
  for k,i in enumerate(vs):
   ds=[domain(j)for j in vs[k:]];assert current==('I',conj(ds),'F')
   consequent=('I',conj(ds[1:]),'F')if len(ds)>1 else 'F'
   row,sup=coords(i);assert row not in fv(consequent) and sup not in fv(consequent)
   ne=('Ex',row,('Ex',sup,domain(i)));assert fv(ne)=={1}
   current=consequent
  assert current=='F';return current
 for vs in [[],[0],[0,1,4],[2,17]]:assert drop(vs)=='F'
 reject('binary F3 noncanonical front binder order',lambda:eq(['u','v','up','vp','z','zp'],first_free(expected['F3_A'][2])))
 # Meaningful source-contract and hygiene corruptions, not proof-replay controls.
 bad=copy.deepcopy(actual);bad['F0_A'][-1][-1]=A(D('u'),A(D('v'),D('z')))
 reject('output-first typing changed',lambda:eq(bad,expected))
 bad=copy.deepcopy(actual);bad['F1_S'][-1][1]=A(D('u'),I('F','F'))
 reject('unary conjunction gained trailing True',lambda:eq(bad,expected))
 bad=copy.deepcopy(qs);bad[5]=close([0,1],e(mul(x,s(y)),plus(mul(x,y),y)))
 reject('Q5 wrong added operand',lambda:eq(bad,qs))
 bad=copy.deepcopy(qs);bad[6]=close([0,1],imp(neg(e(x,zero)),e(s(y),x)))
 reject('Q6 existential lost',lambda:eq(bad,qs))
 reject('unpaid CADJ Iff swap treated as alpha',lambda:eq(db(out),db(wanted)))
 bad=NX(zz,NQ(uu,IFF(NR(zz,uu),NI(NR(5,uu),NB(uu,carg,probe)))))
 reject('CADJ changed free argument',lambda:eq(db(swapped),db(bad)))
 bad=NX(b,NQ(uu,IFF(NR(b,uu),NI(NR(b,uu),NB(uu,carg,probe)))))
 reject('CADJ witness captures free argument',lambda:eq(db(swapped),db(bad)))
 reject('probe equals computed R binder',lambda:reserve_guard(1,1,17,set(range(1,17))))
 reject('probe equals computed E binder',lambda:reserve_guard(1,1,19,set(range(1,19))))
 reject('zero source argument',lambda:reserve_guard(0,1,20,{1}))
 reject('guard-tail order changed',lambda:drop([1,0]))
 reject('duplicate coordinate pair',lambda:drop([0,0]))
 bad=dict(discharge,elimination_order=['row','support']);reject('wrong existential elimination order',lambda:eq(bad,discharge))
 bad=dict(discharge,parameter_assumption='Dom_a(a)');reject('parameter hypothesis retained',lambda:eq(bad,discharge))
 bad=dict(discharge,native_endpoint=2);reject('nonliteral false endpoint',lambda:eq(bad,discharge))
 return {'status':'INDEPENDENT_CONVENTIONAL_SOURCE_AND_CONTRACT_REVIEW_PASS','graph_statements':20,'literal_original_EQ':6,'literal_original_Q':7,'native_roots_read_without_replay':['sourceNeighborhoodCadj','nativeIrreflexivityPositiveLabel'],'decoded_endpoint_nodes':nodes+rnodes,'numeric_hygiene_samples':samples,'programs_checked':len(reg['programs']),'negative_controls':controls,'guards':guards,'inputs':inputs,'runtime_seconds':time.monotonic()-START,'scope':'Conventional mathematical proof review plus compact source/contract checks. No producer imports, native forest replay, expanded macro/program serialization, kernel theorem, ordinary-Q history integration, machine theorem, or weak-base bound. The guard-tail model uses the reviewed FV contract; it does not expand Delta.','proof_review':'review-note.txt','candidate_defects':[],'limits':{'per_file_bytes':3*1048576,'terms_per_source':50000,'runtime_seconds':25}}
if __name__=='__main__':
 out=HERE/'receipt-v2.json';assert not out.exists()
 result=run();result['reviewer_sha256']=sha(Path(__file__).read_bytes());out.write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8');print(json.dumps({k:result[k]for k in ['status','runtime_seconds','graph_statements','literal_original_EQ','literal_original_Q','decoded_endpoint_nodes','negative_controls']}));print('reviewer',result['reviewer_sha256']);print('receipt',sha(out.read_bytes()))