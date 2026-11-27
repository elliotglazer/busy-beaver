from pathlib import Path
import ast,argparse,hashlib,json,time,difflib
ROOT=Path(__file__).resolve().parents[3];HERE=Path(__file__).resolve().parent
BASE='lanes/integration/pra-proof-translation-technique-review/'
PINS={
 'proof_v2':(BASE+'ordinary-q-functional-compiler/pra-ordinary-q-functional-compiler-v2.txt','96c79a673e3eceb0d0b44ce959868224065af3a6e824eddabac740babc39852a'),
 'binding':(BASE+'ordinary-q-functional-compiler/canonical-supplier-binding-v2.txt','7135126741a062280af1e6cbccf5ec45e7d8c0e0df434ee6fc4eadb707e19572'),
 'diff':(BASE+'ordinary-q-functional-compiler/functional-deduction-order-v2.diff','81d6185e2e849d114f8bc64dc2f1dd837f00b03ad88694d7662252e7d2a82f9b'),
 'macro':(BASE+'ordinary-q-functional-compiler/macro-expansion-convention-v2.txt','9a3d2a6a99e1f979ca8efaf1698a1e79035f896db02f753cf2d801fe96044fae'),
 'registry':(BASE+'ordinary-q-fixed-suppliers/fixed-supplier-contracts-v2.json','186c8793ff89c473805b92426e8e02edc297f8ae331adee884063e93cc5f4836'),
 'original':('lanes/logical-basis/bb195-metatheory/ordinary-q-flat-verifier.py','25ad17631deb177a4f53f0c2a6850d8843b66bafb217e2dbfe5d6535b7fb3284'),
 'FS':('lanes/k-schema/viable-alternative/functional-term-value-substitution-proof.txt','4f87e431ef162f11681c1b8e44eb63e73904c6961bae86b6e235cc257c599c52'),
 'freshness':('lanes/k-schema/viable-alternative/functional-substitution-output-freshness-addendum.txt','fcbf9e01d60c01dd5b715ddcfe3752c57a1ffeef7804e83c7ba06bd987009809'),
 'RelCompile':(BASE+'relational-row-compiler/pra-intermediate-relational-row-compiler.txt','505a42c4aece3ee70345105f95602e545fa0b438f4770b61c950aa49b07aeef3'),
 'UI':(BASE+'ui-normal-form-consumer/pra-ui-normal-form-consumer-v2.txt','cfed43604a0db171450538b98d0b913437f0a2da2d53cd653ce959256b75e9a4'),
 'Alpha':(BASE+'ui-normal-form-consumer/pra-positive-alpha-comparison-corollary-v2.txt','c6fbb6f3e8fb7566441dd35ecb65e4190ce1e4d7e457a6ad57b7717272b5d8b6')}
F=('f',)
def V(i):return ('v',i)
def I(a,b):return ('i',a,b)
def Q(x,a):return ('q',x,a)
def R(x,y):return ('r',x,y)
def Eq(a,b):return ('e',a,b)
def N(a):return I(a,F)
def Ex(x,a):return N(Q(x,N(a)))
def close(xs,a):
 for x in reversed(xs):a=Q(x,a)
 return a
def fv(a):
 if a==F:return set()
 if a[0]=='r':return set(a[1:])
 if a[0]=='i':return fv(a[1])|fv(a[2])
 return fv(a[2])-{a[1]}
def K(a,b):return I(a,I(b,a))
def S(a,b,c):return I(I(a,I(b,c)),I(I(a,b),I(a,c)))
def validate(rows,context):
 for i,(rule,args,f) in enumerate(rows):
  if rule=='ASSUME':assert f in context
  elif rule=='K':assert f==K(*args)
  elif rule=='S':assert f==S(*args)
  elif rule=='V':a,x=args;assert x not in fv(a) and f==I(a,Q(x,a))
  elif rule=='QK':x,a,b=args;assert f==I(Q(x,I(a,b)),I(Q(x,a),Q(x,b)))
  elif rule=='MP':
   p,q=args;assert 0<=p<i and 0<=q<i and rows[p][2]==I(rows[q][2],f)
  elif rule=='GEN':
   x,p=args;assert 0<=p<i and all(x not in fv(h) for h in context) and f==Q(x,rows[p][2])
  else:raise AssertionError(rule)
 return rows[-1][2]
def abstract(rows,H,context):
 assert H in context;validate(rows,context);remaining=[h for h in context if h!=H];out=[];mapped=[]
 def put(rule,args,f):out.append((rule,args,f));return len(out)-1
 def mp(p,q):
  f=out[p][2];assert f[0]=='i' and f[1]==out[q][2];return put('MP',(p,q),f[2])
 def identity():
  p=put('K',(H,I(H,H)),K(H,I(H,H)));q=put('K',(H,H),K(H,H));s=put('S',(H,I(H,H),H),S(H,I(H,H),H));return mp(mp(s,p),q)
 for i,(rule,args,P) in enumerate(rows):
  if rule=='ASSUME' and P==H:r=identity()
  elif rule in ('ASSUME','K','S','V','QK'):
   p=put(rule,args,P);k=put('K',(P,H),K(P,H));r=mp(k,p)
  elif rule=='MP':
   p,q=args;A=rows[q][2];s=put('S',(H,A,P),S(H,A,P));r=mp(mp(s,mapped[p]),mapped[q])
  elif rule=='GEN':
   x,p=args;A=rows[p][2];assert x not in fv(H) and all(x not in fv(h) for h in remaining)
   g=put('GEN',(x,mapped[p]),Q(x,I(H,A)));qk=put('QK',(x,H,A),I(Q(x,I(H,A)),I(Q(x,H),Q(x,A))));major=mp(qk,g)
   minor=put('V',(H,x),I(H,Q(x,H)))
   k=put('K',(out[major][2],H),K(out[major][2],H));wh=mp(k,major)
   s=put('S',(H,Q(x,H),Q(x,A)),S(H,Q(x,H),Q(x,A)));r=mp(mp(s,wh),minor)
  else:raise AssertionError(rule)
  assert out[r][2]==I(H,P);mapped.append(r)
 validate(out,remaining);return out

def source_arrays(source):
 env={'F':F,'Z':('z',),'x':V(0),'y':V(1),'z':V(2),'u':V(3)}
 fun={'Eq':Eq,'I':I,'Q':Q,'Not':N,'Ex':Ex,'close':close,'Su':lambda x:('s',x),'Add':lambda x,y:('+',x,y),'Mul':lambda x,y:('*',x,y)}
 def ev(n):
  if isinstance(n,ast.Name):return env[n.id]
  if isinstance(n,ast.Constant):return n.value
  if isinstance(n,(ast.Tuple,ast.List)):return tuple(ev(x) for x in n.elts)
  assert isinstance(n,ast.Call) and isinstance(n.func,ast.Name) and not n.keywords
  return fun[n.func.id](*(ev(x) for x in n.args))
 out={}
 for n in ast.parse(source).body:
  if isinstance(n,ast.Assign) and len(n.targets)==1 and isinstance(n.targets[0],ast.Name) and n.targets[0].id in ['EQ_AXIOMS','Q_AXIOMS']:out[n.targets[0].id]=ev(n.value)
 return out

def expected_graphs():
 def imp(a,b):return ['Imp',a,b]
 def and_(a,b):return ['And',a,b]
 def d(x):return ['D',x]
 def e(x,y):return ['E',x,y]
 def z(x):return ['Z',x]
 def uc(xs,a):return ['AllTuples',xs,a]
 def ex(x,a):return ['ExTuple',x,a]
 out=[]
 out.append(('E0',uc(['u','v'],imp(e('u','v'),and_(d('u'),d('v'))))))
 out.append(('E1',uc(['u'],imp(d('u'),e('u','u')))))
 out.append(('E2',uc(['u','v'],imp(e('u','v'),e('v','u')))))
 out.append(('E3',uc(['u','v','w'],imp(e('u','v'),imp(e('v','w'),e('u','w'))))))
 out.append(('Z0',uc(['u'],imp(z('u'),d('u')))))
 out.append(('Z1',uc([],ex('u',z('u')))))
 out.append(('Z2',uc(['u','v'],imp(z('u'),imp(z('v'),e('u','v'))))))
 out.append(('Z3',uc(['u','v'],imp(z('u'),imp(e('u','v'),z('v'))))))
 for f,k in [('S',1),('A',2),('M',2)]:
  vs=['u'] if k==1 else ['u','v'];ups=['up'] if k==1 else ['up','vp'];dom=d('u') if k==1 else and_(d('u'),d('v'));eqs=e('u','up') if k==1 else and_(e('u','up'),e('v','vp'));g=lambda xs,v:[f,*xs,v]
  out.extend([('F0_'+f,uc(vs+['z'],imp(g(vs,'z'),and_(d('z'),dom)))),('F1_'+f,uc(vs,imp(dom,ex('z',g(vs,'z'))))),('F2_'+f,uc(vs+['z','w'],imp(g(vs,'z'),imp(g(vs,'w'),e('z','w'))))),('F3_'+f,uc((['u','up'] if k==1 else ['u','up','v','vp'])+['z','zp'],imp(eqs,imp(e('z','zp'),imp(g(vs,'z'),g(ups,'zp'))))))])
 return out

def main():
 start=time.monotonic();inputs={}
 for key,(name,pin) in PINS.items():
  raw=(ROOT/name).read_bytes();assert hashlib.sha256(raw).hexdigest()==pin and len(raw)<3*1024*1024;inputs[key]={'path':name,'sha256':pin,'bytes':len(raw)}
 folder=ROOT/(BASE+'ordinary-q-functional-compiler');computed=''
 for a,b in [('pra-ordinary-q-functional-compiler.txt','pra-ordinary-q-functional-compiler-v2.txt'),('canonical-supplier-binding-v1.txt','canonical-supplier-binding-v2.txt')]:computed+=''.join(difflib.unified_diff((folder/a).read_text(encoding='utf-8-sig').splitlines(True),(folder/b).read_text(encoding='utf-8-sig').splitlines(True),fromfile=a,tofile=b))
 assert computed==(ROOT/PINS['diff'][0]).read_text(encoding='utf-8-sig')
 reg=json.loads((ROOT/PINS['registry'][0]).read_bytes());expected=expected_graphs();assert [(r['name'],r['formula']) for r in reg['graph_contracts']]==expected
 arrays=source_arrays((ROOT/PINS['original'][0]).read_text());normalize=lambda x:json.loads(json.dumps(x))
 assert reg['original_EQ']==normalize(arrays['EQ_AXIOMS']) and reg['original_Q']==normalize(arrays['Q_AXIOMS'])
 assert len(expected)==20 and len(reg['original_EQ'])==6 and len(reg['original_Q'])==7
 assert reg['final_discharge']['existential_order']==['row','support'] and reg['final_discharge']['elimination_order']==['support','row']
 H,J=R(5,6),R(7,9);rows=[('ASSUME',(),J),('GEN',(8,0),Q(8,J))];first=abstract(rows,H,[H,J]);second=abstract(first,J,[J]);assert validate(second,[])==I(J,I(H,Q(8,J)))
 negatives=[]
 for x,name in [(5,'GEN captures discharged H'),(7,'GEN captures remaining J')]:
  try:abstract([('ASSUME',(),J),('GEN',(x,0),Q(x,J))],H,[H,J])
  except AssertionError:negatives.append(name)
  else:raise AssertionError(name)
 B=R(3,4);wrapped=B
 for x in [4,3]:wrapped=Q(x,wrapped)
 assert wrapped==Q(3,Q(4,B)) and wrapped!=Q(4,Q(3,B));negatives.append('reversed pair wrappers change literal endpoint')
 assert reg['graph_contracts'][5]['formula'][1]==[];negatives.append('existential Z1 is not universally closed over its bound output')
 assert reg['graph_contracts'][15]['formula'][1]==['u','up','v','vp','z','zp'];negatives.append('binary F3 interleaving cannot be silently permuted')
 phases={'Value':[],'VI':[],'FI':['VI'],'TS':['Value'],'FS':['TS'],'UI':['Value','FS'],'Rows':['UI']};seen=set()
 for name,lower in phases.items():assert set(lower)<=seen;seen.add(name)
 result={'status':'INDEPENDENT_FUNCTIONAL_SOURCE_INTERFACE_CHECK_PASS','inputs':inputs,'exact_v2_diff':True,'exact_graph_contracts':20,'exact_original_EQ_Q_arrays':[6,7],'fixed_row_total':33,'NE_is_separate':True,'partial_deduction_rows':[len(first),len(second)],'partial_deduction_endpoint':'J -> H -> All8 J, closed after both abstractions','phase_order':list(phases),'negative_controls':negatives,'scope':'Static sources, symbolic small logical deductions and fixed interface only; no producer imports/execution, macro expansion, native packets or new endpoint. Universal theorem is audited in the review.','seconds':time.monotonic()-start,'checker_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
 assert result['seconds']<25
 ap=argparse.ArgumentParser();ap.add_argument('--receipt');args=ap.parse_args()
 if args.receipt:
  p=HERE/args.receipt;assert p.parent.resolve()==HERE
  with p.open('x',encoding='utf-8') as f:json.dump(result,f,indent=2);f.write('\n')
 print(json.dumps({k:result[k] for k in ['status','seconds','exact_graph_contracts','exact_original_EQ_Q_arrays','partial_deduction_rows','negative_controls']}))
if __name__=='__main__':main()
