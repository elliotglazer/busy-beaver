"""Bounded source/interface checks only. No proof expansion or native replay."""
from pathlib import Path
import copy,hashlib,importlib.util,json,sys,time
HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[3]
start=time.perf_counter()
BASE=ROOT/'lanes/integration/pra-proof-translation-technique-review'
MAP=BASE/'ordinary-q-next-dependency-map.json'
known=json.loads(MAP.read_text(encoding='utf-8-sig'))['source_ids']
S={}
def pin(key,path,expected=None):
 p=ROOT/path; b=p.read_bytes(); h=hashlib.sha256(b).hexdigest()
 if expected: assert h==expected,(key,h)
 S[key]={'path':p.relative_to(ROOT).as_posix(),'sha256':h,'bytes':len(b)}
 return p
for key in ['QH','QV','QC','AR','SR','GC','G20','DN','DF','FS','FA','AI','CI','EA','VTA','APP','NC','IR','ER','SOURCE218']:
 z=known[key];pin(key,z['path'],z['sha256'])
M='lanes/logical-basis/bb195-metatheory/'
for key,file in [('ADD','addition-functionality-and-congruence.txt'),('MUL','multiplication-functionality.txt'),('MULC','multiplication-congruence.txt'),('UNIT','arithmetic-unit-laws.txt'),('DS','delta-domain-successor.txt'),('SI','successor-injectivity-finite-derivation.txt'),('SN','successor-nonzero-finite-derivation.txt'),('ARREC','addition-successor-recursion.txt'),('MRREC','multiplication-successor-recursion.txt')]:pin(key,M+file)
pin('MACRO','lanes/integration/pra-proof-translation-technique-review/ordinary-q-functional-compiler/macro-expansion-convention-v2.txt','9a3d2a6a99e1f979ca8efaf1698a1e79035f896db02f753cf2d801fe96044fae')
pin('REL','lanes/integration/pra-proof-translation-technique-review/relational-row-compiler/pra-intermediate-relational-row-compiler.txt')
pin('UI2','lanes/integration/pra-proof-translation-technique-review/ui-normal-form-consumer/pra-ui-normal-form-consumer-v2.txt','cfed43604a0db171450538b98d0b913437f0a2da2d53cd653ce959256b75e9a4')
pin('ALPHA2','lanes/integration/pra-proof-translation-technique-review/ui-normal-form-consumer/pra-positive-alpha-comparison-corollary-v2.txt','c6fbb6f3e8fb7566441dd35ecb65e4190ce1e4d7e457a6ad57b7717272b5d8b6')
orig=pin('ORIGINAL',M+'ordinary-q-flat-verifier.py','25ad17631deb177a4f53f0c2a6850d8843b66bafb217e2dbfe5d6535b7fb3284')
pin('NATIVE_READER','lanes/equality-seed/full-q-n-calculus/review_native_implication_transport.py','e5c1ef4a68cd35245203af5062dd8320c0f258728b2aeda5e680889bd71e934e')
pin('Q218_CHECKER',M+'check-native-library-q218.py','b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750')
cp=pin('CADJ_CERT',M+'native-q218-neighborhood-cadj-certificate.json','f8a7a36dc8e3eea65d6f5515a126f1c62835d6a884e48e026d9d86cd11f9d3cd')
ip=pin('IRR_CERT',M+'native-irreflexivity-r00-certificate.json','e7734b521018f47b251b4105a8fccee2b9b741491b50c65997b509781237beb3')
pin('CADJ_REVIEW','lanes/k-schema/viable-alternative/native-neighborhood-cadj-independent-review.txt','75a9420e49b81d29f55097a4011cec359e18852e7edc6f4a5d56ac8ecec8e9cb')
pin('IRR_REVIEW','lanes/equality-seed/full-q-n-calculus/native-r00-erasure-independent-review.txt','510fe51ebfa1aef9090f7b64a9f3712ab4ff4e7017b3a3c66eb2ee2437ccf359')
# Independently build all original literal theory rows; only import source defs.
sp=importlib.util.spec_from_file_location('fixed_supplier_original',orig)
o=importlib.util.module_from_spec(sp);sys.modules[sp.name]=o;sp.loader.exec_module(o)
F=('f',)
def V(i):return ('v',i)
def I(a,b):return ('i',a,b)
def Q(x,a):return ('q',x,a)
def N(a):return I(a,F)
def Ex(x,a):return N(Q(x,N(a)))
def Eq(a,b):return ('e',a,b)
def Su(a):return ('s',a)
def Add(a,b):return ('+',a,b)
def Mul(a,b):return ('*',a,b)
def UC(xs,a):
 for x in reversed(xs):a=Q(x,a)
 return a
x,y,z,w=map(V,range(4));zero=('z',)
eqs=(UC([0],Eq(x,x)),UC([0,1],I(Eq(x,y),Eq(y,x))),UC([0,1,2],I(Eq(x,y),I(Eq(y,z),Eq(x,z)))),UC([0,1],I(Eq(x,y),Eq(Su(x),Su(y)))),UC([0,1,2,3],I(Eq(x,z),I(Eq(y,w),Eq(Add(x,y),Add(z,w))))),UC([0,1,2,3],I(Eq(x,z),I(Eq(y,w),Eq(Mul(x,y),Mul(z,w))))))
qs=(UC([0],N(Eq(Su(x),zero))),UC([0,1],I(Eq(Su(x),Su(y)),Eq(x,y))),UC([0],Eq(Add(x,zero),x)),UC([0,1],Eq(Add(x,Su(y)),Su(Add(x,y)))),UC([0],Eq(Mul(x,zero),zero)),UC([0,1],Eq(Mul(x,Su(y)),Add(Mul(x,y),x))),UC([0],I(N(Eq(x,zero)),Ex(1,Eq(Su(y),x)))))
assert eqs==o.EQ_AXIOMS and qs==o.Q_AXIOMS
# Graph contracts are macro-level ASTs, not opaque claimed proof formulas.
def C(m,*args):return [m,*args]
def Imp(a,b):return ['Imp',a,b]
def And(*args):
 assert args
 return args[0] if len(args)==1 else ['And',args[0],And(*args[1:])]
def All(vs,a):return ['AllTuples',vs,a]
def Some(v,a):return ['ExTuple',v,a]
def D(u):return C('D',u)
def E(u,v):return C('E',u,v)
graphs=[]
def graph(name,vs,body,deps):graphs.append({'name':name,'formula':All(vs,body),'program_dependencies':deps})
graph('E0',['u','v'],Imp(E('u','v'),And(D('u'),D('v'))),['projection'])
graph('E1',['u'],Imp(D('u'),E('u','u')),['EQBASE'])
graph('E2',['u','v'],Imp(E('u','v'),E('v','u')),['EQBASE'])
graph('E3',['u','v','w'],Imp(E('u','v'),Imp(E('v','w'),E('u','w'))),['EQBASE'])
graph('Z0',['u'],Imp(C('Z','u'),D('u')),['projection'])
graph('Z1',[],Some('u',C('Z','u')),['CARD','CUT0'])
graph('Z2',['u','v'],Imp(C('Z','u'),Imp(C('Z','v'),E('u','v'))),['ZERO'])
graph('Z3',['u','v'],Imp(C('Z','u'),Imp(E('u','v'),C('Z','v'))),['ZERO'])
for f,args,primes,deps in [('S',['u'],['up'],['SUCTOTAL','CUTS','SUCCFUN']),('A',['u','v'],['up','vp'],['CUTF','ADD']),('M',['u','v'],['up','vp'],['CUTF','MUL'])]:
 g=C(f,*args,'z')
 graph('F0_'+f,args+['z'],Imp(g,And(D('z'),*(D(a) for a in args))),['projection'])
 graph('F1_'+f,args,Imp(And(*(D(a) for a in args)),Some('z',g)),deps)
 graph('F2_'+f,args+['z','w'],Imp(g,Imp(C(f,*args,'w'),E('z','w'))),deps)
 graph('F3_'+f,[x for pair in zip(args,primes) for x in pair]+['z','zp'],Imp(And(*(E(a,b) for a,b in zip(args,primes))),Imp(E('z','zp'),Imp(g,C(f,*primes,'zp')))),deps)
def free_tuple_order(a,bound=()):
 if a[0] in ('D','E','Z','S','A','M'): return list(dict.fromkeys(x for x in a[1:] if x not in bound))
 if a[0]=='ExTuple': return free_tuple_order(a[2],bound+(a[1],))
 out=[]
 for child in a[1:]:
  for x in free_tuple_order(child,bound):
   if x not in out:out.append(x)
 return out
assert len(graphs)==20 and len({g['name'] for g in graphs})==20
for g in graphs: assert g['formula'][1]==free_tuple_order(g['formula'][2])
# Dependency records bind the specific conventional deductions; they are not rules.
recipes=[('SR',[],['SR']),('PU',['SR'],['GC']),('CARD',['PU'],['DN','DS']),('EQBASE',['CARD'],['ADD']),('ADD',['EQBASE','PU','CARD'],['ADD']),('MUL',['EQBASE','CARD'],['MUL','MULC']),('ZERO',['EQBASE','PU'],['UNIT','MULC']),('SUCCFUN',['ADD','ZERO','CARD'],['ADD']),('SUCCINJ',['SUCCFUN','PU','CARD'],['SI']),('SUCCNZ',['CARD'],['SN']),('UNITS',['ADD','MUL','ZERO','CARD'],['UNIT']),('SUCTOTAL',['CARD','EQBASE','ZERO'],['DS']),('ADDREC',['SUCCFUN','ADD','CARD'],['ARREC']),('MULREC',['SUCCFUN','MUL','CARD','PU'],['MRREC']),('CUT0',['UNITS','SUCCNZ','EQBASE','ADD','MUL','SUCCFUN'],['DN']),('CUTS',['CUT0','SUCCINJ','SUCTOTAL','ADDREC','MULREC'],['DS']),('CUTF',['CUTS','UNITS','ADDREC','MULREC'],['DF'])]
seen=set()
for name,deps,sources in recipes:
 assert set(deps)<=seen and set(sources)<=S.keys();seen.add(name)
for g in graphs:assert set(g['program_dependencies'])<=seen|{'projection'}
# Source-only DAG identity reconstruction of exact NC/IRR interfaces.
class DAG:
 def __init__(self,c):
  self.d=[];self.ids={};self.map=[]
  for t in c['terms']:
   z=tuple(t) if t[0] in ('NUM','VAR') else (t[0],self.map[t[1]],self.map[t[2]])
   self.map.append(self.put(*z))
 def put(self,*t):
  if t not in self.ids:self.ids[t]=len(self.d);self.d.append(t)
  return self.ids[t]
 def I(self,a,b):return self.put('I',a,b)
 def Q(self,a,b):return self.put('Q',a,b)
 def R(self,a,b):return self.put('R',a,b)
 def E(self,a,b):return self.put('E',a,b)
 def N(self,a):return self.I(a,self.put('NUM',1))
 def A(self,a,b):return self.N(self.I(a,self.N(b)))
 def iff(self,a,b):return self.A(self.I(a,b),self.I(b,a))
 def Ex(self,v,a):return self.N(self.Q(v,self.N(a)))
 def nb(self,q,a,b):return self.A(self.Q(q,self.iff(self.R(a,q),self.R(b,q))),self.Q(q,self.iff(self.R(q,a),self.R(q,b))))
def nc_check(c):
 assert c['source_pin']==S['SOURCE218']['sha256']
 d=DAG(c);s=next(s for s in c['templates'] if s['name']=='sourceNeighborhoodCadj')
 a,b,q=[d.map[i] for i in s['parameters']];u=d.R(a,b);z=d.E(a,b)
 r=d.R(z,u);p=d.R(a,u);nb=d.nb(q,u,b)
 target=d.Ex(z,d.Q(u,d.A(d.I(d.I(p,nb),r),d.I(r,d.I(p,nb)))))
 assert d.map[s['output']]==target
 assert [[d.map[i] for i in pair] for pair in s['disequalities']]==[[u,z],[u,b],[q,z],[q,b],[q,u],[q,a]]
 normal=d.Ex(z,d.Q(u,d.iff(r,d.I(p,nb))))
 assert normal!=target # A logical swap is mandatory, not alpha.
 assert not s.get('guards')
 assert not any(r['rule'] in ('GATE','HYP') for t in c['templates'] for r in t['proof'])
 return len(c['terms']),len(c['templates'])
nc=json.loads(cp.read_text());native_counts=nc_check(nc)
ir=json.loads(ip.read_text());di=DAG(ir)
for s in ir['templates'][-3:]:
 if s['parameters']:
  a=di.map[s['parameters'][0]];out=di.I(di.R(a,a),di.put('NUM',1))
  if s['name'].startswith('nativeUniversal'):out=di.Q(a,out)
  assert di.map[s['output']]==out
  assert [[di.map[i] for i in p] for p in s['disequalities']]==[[a,di.put('NUM',0)]]
 else:assert di.map[s['output']]==di.I(di.R(di.put('NUM',0),di.put('NUM',0)),di.put('NUM',1))
# Small numerical guards; diagnosis only, universal inequalities proved in note.
def ii(a,b):return 2*(a+b)*(a+b+1)+4*b
for a in range(5):
 for b in range(5):
  u=ii(a,b)+1;z=ii(a,b)+3;q=1+max(a,b,u,z)
  assert u!=z and u>b and z>a and q not in (a,b,u,z)
assert ii(0,0)+1==1
# Meaningful source/contract corruptions, explicitly not a proof replay suite.
negative=[]
def reject(name,fn):
 try:fn()
 except (AssertionError,ValueError,KeyError):negative.append(name);return
 raise AssertionError('accepted '+name)
def nc_bad_guard():
 c=copy.deepcopy(nc);c['templates'][-1]['disequalities']=c['templates'][-1]['disequalities'][:-1];nc_check(c)
def nc_bad_output():
 c=copy.deepcopy(nc);c['templates'][-1]['output']=c['templates'][-1]['parameters'][0];nc_check(c)
reject('missing native probe guard',nc_bad_guard);reject('wrong native CADJ endpoint',nc_bad_output)
def wrong_q5():
 a=list(qs);a[5]=UC([0,1],Eq(Mul(Su(x),y),Add(Mul(x,y),x)));assert tuple(a)==o.Q_AXIOMS
reject('recursion moved to first product argument',wrong_q5)
def wrong_q6():assert UC([0,1],I(N(Eq(x,zero)),Ex(1,Eq(Su(y),x))))==o.Q_AXIOMS[6]
reject('Q6 existential label universally closed',wrong_q6)
def guard_contract(V):
 pairs=[(2*i+3,2*i+4) for i in V]
 assert len(set(V))==len(V) and V==sorted(V)
 assert len({v for pair in pairs for v in pair})==2*len(V)
 for j,pair in enumerate(pairs):
  fv_tail={1}|{v for p in pairs[j+1:] for v in p}
  assert not (set(pair)&fv_tail)
 return len(pairs)
assert guard_contract([0,2,5])==3 and guard_contract([])==0
reject('duplicate source-coordinate factor',lambda:guard_contract([0,0]))
def bad_capture():assert not ({3,4}&{1,4,7,8})
reject('existential consequent captures support coordinate',bad_capture)
def bad_false():assert ii(0,1)+1==1
reject('nonzero atom treated as falsity alias',bad_false)
registry={'status':'SOURCE_CONTRACT_REGISTRY_NOT_A_SERIALIZED_PROOF','macro_pin':S['MACRO'],'graph_contracts':graphs,'original_EQ':eqs,'original_Q':qs,'programs':[{'name':n,'earlier_programs':d,'source_ids':s} for n,d,s in recipes],'final_discharge':{'guard_order':'increasing V, right-associated, no trailing True','empty_guard':['Imp','F','F'],'domain':'Dom_a(row) AND (Dom_a(support) AND Rel_a(Delta))','existential_order':['row','support'],'elimination_order':['support','row'],'native_endpoint':1,'parameter_assumption':None},'native_CADJ_requires_paid_conjunct_swap':True,'probe_includes_numeric_native_binders':['E(a,b)','R(a,b)']}
manifest={'status':'EXACT_SOURCE_PINS_NOT_PROOF_PREMISES','sources':S,'construction_note':{'path':(HERE/'fixed-supplier-construction-v1.txt').relative_to(ROOT).as_posix(),'sha256':hashlib.sha256((HERE/'fixed-supplier-construction-v1.txt').read_bytes()).hexdigest()}}
receipt={'status':'SOURCE_AND_INTERFACE_CHECK_PASS_ONLY','seconds':time.perf_counter()-start,'ordinary_EQ_exact':6,'ordinary_Q_exact':7,'graph_contracts':20,'source_programs':len(recipes),'native_CADJ_terms_schemas':native_counts,'native_IRR_interfaces':3,'numeric_guard_samples':25,'negative_controls':negative,'native_replay_performed':False,'expanded_packets':0,'scope':'Pins, exact source axiom constructors, native endpoint/guard shapes, finite dependency order and final-discharge freshness; not a replay or checker for the conventional arithmetic proof.'}
assert receipt['seconds']<10
for name,obj in [('fixed-supplier-contracts-v2.json',registry),('source-manifest-v2.json',manifest),('source-interface-check-v2.json',receipt)]:
 data=json.dumps(obj,indent=2)+'\n';assert len(data.encode())<3*1024*1024
 with (HERE/name).open('x',encoding='utf-8') as f:f.write(data)
 print(name,hashlib.sha256((HERE/name).read_bytes()).hexdigest(),(HERE/name).stat().st_size)
print(json.dumps({'status':receipt['status'],'seconds':receipt['seconds'],'negative_controls':len(negative)}))
