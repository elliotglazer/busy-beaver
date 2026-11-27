"""Independent bounded replay of the initial AS-domain proof, no tree expansion."""
from pathlib import Path
from functools import lru_cache
from collections import Counter
from datetime import datetime,timezone
import ast,copy,hashlib,json
H=Path(__file__).resolve().parent
B=H.parents[2]
M=B/'lanes/logical-basis/bb195-metatheory'
EPS=B/'lanes/equality-seed/full-q-n-calculus'
CP='8bebd7a3e8f9246074688ecec2c35e646d119305b8bebc2dd53d8775128753e2'
PP='3616f0eacb87e4f1261621014cd2fd47f825f99a93a7cf698bfa063a97e99c36'
RP='e5c1ef4a68cd35245203af5062dd8320c0f258728b2aeda5e680889bd71e934e'
SP='70cfd2c7fb18e49ac47d0e2ce9b578f4d3ef69943a8bad1efd72d167cea5ddfd'
def load(p,pin):
 r=p.read_bytes(); assert hashlib.sha256(r).hexdigest()==pin
 return json.loads(r)
C=load(M/'native-as-domain-nonempty-certificate.json',CP)
P=load(M/'native-r-only-library-q218.json',PP)
reader=EPS/'review_native_implication_transport.py'
assert hashlib.sha256(reader.read_bytes()).hexdigest()==RP
module=ast.parse(reader.read_text())
core=copy.deepcopy(next(n for n in module.body if isinstance(n,ast.FunctionDef) and n.name=='check'))
end=next(i for i,n in enumerate(core.body) if isinstance(n,ast.Assert) and "cert['roots']" in ast.unparse(n.test))
core.name='replay';core.body=core.body[1:end]
class OnlyGateName(ast.NodeTransformer):
 def visit_Constant(self,n):
  if n.value=='GATE': return ast.copy_location(ast.Constant(value='GATE_Q218'),n)
  return n
core=OnlyGateName().visit(core)
core.body.append(ast.Return(ast.Tuple(elts=[ast.Name(id=x,ctx=ast.Load()) for x in ('proved','sizes','maxdepth','counts')],ctx=ast.Load())))
ns={'lru_cache':lru_cache,'Counter':Counter}
exec(compile(ast.fix_missing_locations(ast.Module(body=[core],type_ignores=[])),str(reader),'exec'),ns)
# Construct the Q218 TEM source independently, not by the producer's permutation.
def I(a,b):return ['I',a,b]
def Q(x,a):return ['Q',x,a]
def R(a,b):return ['R',a,b]
def E(a,b):return ['E',a,b]
def N(a):return I(a,'F')
def And(a,b):return N(I(a,N(b)))
def Ex(x,a):return N(Q(x,N(a)))
def gate(a,b,c):
 z=E(a,b);u=R(a,b);out=R(z,u);body=I(R(a,u),E(u,b))
 cadj=Ex(z,Q(u,And(I(body,out),I(out,body))))
 ev=I(E(a,b),Q(c,E(a,b)));mv=I(R(a,b),Q(c,R(a,b)))
 return N(I(cadj,I(ev,N(mv))))
ns['expected_gate']=gate
A=load(H/'q218-logical-delta-audit.json','a2583eccf6b374f3a90bdde22216e2d537fa88e3efe3bd3b72fb30829b8fcc29')
assert A['sources']['218']['source_sha256']==SP
assert A['sources']['218']['forms'][1]==gate('a','b','c')
source=B/'lanes/q-machine/viable-alternative/q-full218/source.sites.json'
assert hashlib.sha256(source.read_bytes()).hexdigest()==SP
roots=['asDomainContainsParameter','asDomainEqualityWitnessTransport','asDomainNonempty']
def check(c):
 assert c['format']=='native-as-domain-nonempty-v1'
 assert c['parent_certificate_sha256']==PP and c['source_pin']==SP and c['roots']==roots
 assert len(P['templates'])==95 and len(c['templates'])==98
 assert c['templates'][:95]==P['templates'] and c['terms'][:len(P['terms'])]==P['terms']
 ts=c['terms']
 @lru_cache(None)
 def tree(i):
  a=ts[i];return tuple(a) if a[0] in ('VAR','NUM') else (a[0],tree(a[1]),tree(a[2]))
 V=lambda x:('VAR','asDomain',x)
 a,x,u=map(V,('a','x','u'));f=('NUM',1)
 i=lambda a,b:('I',a,b);q=lambda x,a:('Q',x,a)
 r=lambda a,b:('R',a,b);e=lambda a,b:('E',a,b)
 n=lambda a:i(a,f);ex=lambda x,a:n(q(x,n(a)))
 da=q(u,i(r(a,u),r(x,u)))
 expected=[q(u,i(r(a,u),r(a,u))),i(e(a,x),da),ex(x,da)]
 ne=[frozenset((u,a)),frozenset((u,x)),frozenset((a,x))]
 for k,s in enumerate(c['templates'][95:]):
  assert s['name']==roots[k] and tree(s['output'])==expected[k]
  assert [tree(j) for j in s['parameters']]==([a,u] if k==0 else [a,x,u])
  assert s['guards']==[]
  assert [frozenset(tree(j) for j in z) for z in s['disequalities']]==([] if k==0 else ne)
  assert len(s['proof'])==[4,10,71][k]
  gis=[tree(s['proof'][v['args'][1]]['formula']) for v in s['proof'] if v['rule']=='GEN']
  assert gis==([i(r(a,u),r(a,u))] if k==0 else [i(e(a,x),i(r(a,u),r(x,u)))] if k==1 else [i(e(a,x),i(r(a,u),r(x,u))),i(n(da),n(e(a,x)))])
  for row in s['proof']:
   if row['rule']=='H3':assert [tree(j) for j in row['args']]==[a,u,x]
   if row['rule']=='H5':assert [tree(j) for j in row['args']]==[x,a]
 proved,sizes,depths,counts=ns['replay'](c)
 reachable=set();prims=set()
 def visit(name,j):
  if (name,j) in reachable:return
  reachable.add((name,j));row=proved[name]['proof'][j]
  if row['rule']=='CALL':
   t=row['args'][0];visit(t,proved[t]['endpoint'])
  else:
   prims.add(row['rule'])
   if row['rule']=='MP':
    for p in row['args']:visit(name,p)
   elif row['rule']=='GEN':visit(name,row['args'][1])
 for name in roots:visit(name,proved[name]['endpoint'])
 assert prims=={'R8','H1','H3','H5','H6','GATE_Q218','MP','GEN'}
 return {'templates':len(proved),'terms':len(ts),'new_rows':85,'reachable_compact_rows':len(reachable),'reachable_native_rules':sorted(prims),'roots':{n:{'primitive_tree_count':sizes[n],'dependency_depth':depths[n]} for n in roots}}
result=check(C)
negative=[]
for mode in ('u_a_guard','a_x_guard','extra_order_guard','h3_order','h5_orientation','gen_label','self_gen','open_hypothesis','wrong_endpoint','old_gate'):
 d=copy.deepcopy(C);s=d['templates'][-1]
 if mode=='u_a_guard':s['disequalities']=s['disequalities'][1:]
 elif mode=='a_x_guard':s['disequalities']=s['disequalities'][:-1]
 elif mode=='extra_order_guard':s['guards']=[s['parameters'][:2]]
 elif mode=='h3_order':
  r=next(r for r in s['proof'] if r['rule']=='H3');r['args'][1],r['args'][2]=r['args'][2],r['args'][1]
 elif mode=='h5_orientation':next(r for r in s['proof'] if r['rule']=='H5')['args'].reverse()
 elif mode=='gen_label':next(r for r in s['proof'] if r['rule']=='GEN')['args'][0]=s['parameters'][0]
 elif mode=='self_gen':
  j,r=next((j,r) for j,r in enumerate(s['proof']) if r['rule']=='GEN');r['args'][1]=j
 elif mode=='open_hypothesis':s['proof'][0]['rule']='HYP'
 elif mode=='wrong_endpoint':s['output']=d['templates'][-2]['output']
 else:next(r for s in d['templates'] for r in s['proof'] if r['rule']=='GATE_Q218')['rule']='GATE'
 try:check(d)
 except (AssertionError,KeyError,IndexError,ValueError):negative.append(mode)
 else:raise AssertionError(('corruption accepted',mode))
result.update(status='INDEPENDENT_AS_DOMAIN_NONEMPTY_PASS',utc=datetime.now(timezone.utc).isoformat(),certificate_sha256=CP,parent_sha256=PP,source_sha256=SP,reader_sha256=RP,reviewer_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),negative_controls=negative,scope='Initial AS D_a domain only; not arithmetic delta_Q or a kernel theorem. No flat proof expansion.')
out=H/'native-as-domain-nonempty-independent-check.json';assert not out.exists();out.write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result,indent=2))
