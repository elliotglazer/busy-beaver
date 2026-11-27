from pathlib import Path
from functools import lru_cache,wraps
from collections import Counter
import ast,copy,json,hashlib,time
from datetime import datetime,timezone
ROOT=Path(r'C:\Users\glaze\Documents\Codex\2026-11-12\k215-optimization');H=ROOT/'lanes/equality-seed/full-q-n-calculus';S=ROOT/'lanes/k-schema/viable-alternative';M=ROOT/'lanes/logical-basis/bb195-metatheory'
def load(p,sha):
 assert hashlib.sha256(p.read_bytes()).hexdigest()==sha
 return json.loads(p.read_text())
PIN='65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c'
base=load(S/'native-neighborhood-probe-change-certificate.json',PIN);prefix=copy.deepcopy(base)
terms=base['terms'];ix={tuple(t):i for i,t in enumerate(terms)};schemas={s['name']:s for s in base['templates']};nodes=[];ni={};hypid=0
builder=M/'native-atom-alpha.py';assert hashlib.sha256(builder.read_bytes()).hexdigest()=='903964497198d751e46b9713f073b5d3e7431f8abd6f274671bd614695302c8f'
exec(compile(ast.Module(body=[n for n in ast.parse(builder.read_text().replace('assert len(terms)<25000','assert len(terms)<50000').replace('assert len(nodes)<25000','assert len(nodes)<50000')).body if isinstance(n,ast.FunctionDef)],type_ignores=[]),str(builder),'exec'))
F=T('NUM',1);ZERO=T('NUM',0);num=lambda n:T('NUM',n)
driver=S/'build_native_recursive_example.py'
assert hashlib.sha256(driver.read_bytes()).hexdigest()=='03b85864995b80f6248d2ae93c03b2bc5b3f4ea2aa587be18bf1f2ce9fddb5b3'
stack=[];trace=[];branches=Counter()
exec(compile(ast.Module(body=[n for n in ast.parse(driver.read_text()).body if isinstance(n,ast.FunctionDef)],type_ignores=[]),str(driver),'exec'))
req=M/'build-native-empty-row-supported-well.py';assert hashlib.sha256(req.read_bytes()).hexdigest()=='560d6d90a97246fdb61ccc9e9ae36b279e13b78000fd3aac80a73c9f1b6e7925'
exec(compile(ast.Module(body=[n for n in ast.parse(req.read_text()).body if isinstance(n,ast.FunctionDef) and n.name=='required'],type_ignores=[]),str(req),'exec'))
aligner=S/'build_native_actual_c2_constant_edge.py';assert hashlib.sha256(aligner.read_bytes()).hexdigest()=='ad1034463d7b92b37c50ee87891ea31c155fcc04196c5c1e8ace48b57ad63495'
names={'parse','aa','iff','nb','parse_nb','implication_map','align'}
exec(compile(ast.Module(body=[n for n in ast.parse(aligner.read_text()).body if isinstance(n,ast.FunctionDef) and n.name in names],type_ignores=[]),str(aligner),'exec'))
ff=('F',);start=time.monotonic();steps=Counter()
source=load(S/'x0-full-definition-block-v1.json','07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f')
def extract_fun(c):
 ts=c['terms'];false=next(i for i,t in enumerate(ts) if t==['NUM',1])
 def imp(i):assert ts[i][0]=='I';return ts[i][1:]
 def both(i):
  ab,z=imp(i);assert z==false
  a,nb=imp(ab);b,z=imp(nb);assert z==false;return a,b
 def allD(i,v):
  t=ts[i];assert t[0]=='Q' and ts[t[1]]==['NUM',v]
  return imp(t[2])
 def ex(i,v):
  q,z=imp(i);assert z==false
  t=ts[q];assert t[0]=='Q' and ts[t[1]]==['NUM',v]
  body,z=imp(t[2]);assert z==false;return body
 root=c['roots']['X0Constant_X17']
 for v in (19,20,21):_,root=allD(root,v)
 for _ in range(5):_,root=imp(root)
 _,root=both(ex(root,22));_,root=both(ex(root,23))
 for _ in range(3):_,root=both(root)
 return both(root)[0]
TARGET=extract_fun(source);assert TARGET==13385

witness=load(S/'native-c2-whole-witness-coordinate-certificate.json','ca1fa0f1cd297eeab4814eeeb9a2a0543fc9a48359e423737a4147c50411cbad')

outer=load(H/'native-c2-gamma10-outer-alpha-certificate.json','c16f3c4f5be3bab941989600440ef2c378527b178e2e2f4aad18ac77fdc9059e')
a=parse(outer,outer['definitions']['OuterRenamedGamma10'])
def ast_both(a):
 assert a[0]=='I' and a[2]==ff and a[1][0]=='I'
 b=a[1];assert b[2][0]=='I' and b[2][2]==ff
 return b[1],b[2][1]
def ast_ex(a,v):
 assert a[0]=='I' and a[2]==ff and a[1][0:2]==('Q',v)
 b=a[1][2];assert b[0]=='I' and b[2]==ff
 return ast_both(b[1])[1]
for vs in ((26,27),(28,29)):
 for v in vs:
  assert a[0:2]==('Q',v) and a[2][0]=='I';a=a[2][2]
 assert a[0]=='I';a=a[2]
a=ast_ex(ast_ex(a,30),31)
_,A=ast_both(a)
checkA=parse(witness,7330)
for x,y in ((24,101),(26,102),(17,24),(101,26),(102,28),(22,30)):
 checkA=subst(checkA,x,y)
assert A==checkA

fullTarget=parse(source,11429)
assert fullTarget[0:2]==('Q',32) and fullTarget[2][2][0:2]==('Q',33)
matrix=fullTarget[2][2][2][2]
def old_domain(v):return ('Q',2,('I',('R',1,2),('R',v,2)))
def move_members(a):
 if a[0] in ('F','R'):return a
 if a[0]=='I':return ('I',move_members(a[1]),move_members(a[2]))
 assert a[0]=='Q';x,c=a[1:];y={6:32,7:33,30:34}.get(x,x)
 if y!=x:
  assert y not in fv(c)-{x};c=subst(c,x,y)
 return ('Q',y,move_members(c))
B=move_members(A)
assert fv(A)==fv(B)=={1,24,26,28,30}
APP_PAIRS={}
@lru_cache(None)
def align_one(a,b):
 assert time.monotonic()-start<25,'time cap'
 assert fv(a)==fv(b)
 if a==b:
  steps['identity']+=1;return identity(enc(a))
 for value,(oldapp,newapp) in APP_PAIRS.items():
  if a==oldapp and b==newapp:
   steps['shared_app_forward']+=1;return call('gamma0AppRowToCanonical',numeral(value))
  if a==newapp and b==oldapp:
   steps['shared_app_reverse']+=1;return call('gamma0CanonicalAppToRow',numeral(value))
 pair=parse_nb(a,100)
 if pair is not None and b==nb(4096,*pair):
  steps['forward_probe_call']+=1;return call('neighborhoodProbe100To4096',*[numeral(x) for x in pair])
 pair=parse_nb(a,4096)
 if pair is not None and b==nb(100,*pair):
  steps['reverse_probe_call']+=1;return call('neighborhoodProbe4096To100',*[numeral(x) for x in pair])
 assert a[0]==b[0]
 if a[0]=='I':
  steps['implication']+=1
  ar=align_one(b[1],a[1]);bf=align_one(a[2],b[2])
  return implication_map(enc(a[1]),enc(a[2]),enc(b[1]),enc(b[2]),ar,bf)
 assert a[0]=='Q'
 x,c=a[1:];y,d=b[1:]
 if x==y:
  steps['same_binder']+=1;return lift(numeral(x),align_one(c,d))
 steps['changed_binder']+=1
 assert y not in fv(c)-{x}
 af,_=Alpha(c,x,y);cc=subst(c,x,y)
 return compose(af,lift(numeral(y),align_one(cc,d)))

ACTUAL_FILTER=11429;ACTUAL_GAMMA10=11454
assert fv(parse(witness,7298))=={1,6,24,30}
assert fv(parse(witness,7306))=={1,6,26,30}
assert parse(witness,6771)==nb(100,6,7)
assert fv(parse(source,11406))=={1,26,32,34}
assert fv(parse(source,11349))=={1,28,32,34}
assert parse(source,11199)==nb(4096,32,33)
try:
 fwd=align_one(A,B);assert nodes[fwd][2]==I(enc(A),enc(B))
 added=[export('gamma10FilterToMembersRenamed',(),fwd,[list(p) for p in sorted(required(fwd))])]
 for ss in added:assert all(terms[a][0]==terms[b][0]=='NUM' and terms[a][1]!=terms[b][1] for a,b in ss['disequalities'])
 cert={**base,'format':'native-c2-gamma10-filter-member-alpha-v1','templates':prefix['templates']+added,'roots':[ss['name'] for ss in added],'parent_certificate_sha256':PIN,'meaning':'Old aligned Gamma10 Filter implies the same old inner formula after paid member6/7 to32/33 and inner30 to34 alpha. No inner App/domain conversion or full Gamma10/P/U proof.', 'outer_alpha_sha256':'c16f3c4f5be3bab941989600440ef2c378527b178e2e2f4aad18ac77fdc9059e','whole_witness_sha256':'ca1fa0f1cd297eeab4814eeeb9a2a0543fc9a48359e423737a4147c50411cbad','old_filter_source_term':7330,'definition_source_sha256':'07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f','definitions':{'OldAlignedGamma10Filter':enc(A),'MembersRenamedGamma10Filter':enc(B)},'ultimate_actual_filter_source_term':ACTUAL_FILTER,'actual_gamma10_source_term':ACTUAL_GAMMA10,'authoring_caps':{'terms':50000,'proof_dag_nodes':50000,'elapsed_seconds':25,'serialized_bytes':3145728},'scope':'Only paid member6/7 to32/33 and inner30 to34 alpha of exact Gamma10 Filter7330, retaining all old inner definitions. The linked proof must separately supply App/domain conversions to literalFilter11429.'}
 reader=H/'review_native_r00_erasure.py';part=[]
 for st in ast.parse(reader.read_text()).body:
  if isinstance(st,ast.Assign) and isinstance(st.targets[0],ast.Tuple):break
  part.append(st)
 env={'__file__':str(reader)};exec(compile(ast.Module(body=part,type_ignores=[]),str(reader),'exec'),env);replay=env['ns']['replay'];done,sizes,depths,counts=replay(cert)

 def checked(c):
  assert c['templates'][:len(prefix['templates'])]==prefix['templates']
  assert c['terms'][:len(prefix['terms'])]==prefix['terms']
  assert c['ultimate_actual_filter_source_term']==ACTUAL_FILTER
  assert c['actual_gamma10_source_term']==11454
  assert c['roots']==[ss['name'] for ss in added]
  assert c['definitions']=={'OldAlignedGamma10Filter':enc(A),'MembersRenamedGamma10Filter':enc(B)}
  assert c['templates'][-1]['output']==I(enc(A),enc(B))
  return replay(c)
 checked(cert)
 negative=[]
 def bad(label,edit):
  assert time.monotonic()-start<25
  c=copy.deepcopy(cert);edit(c)
  try:checked(c)
  except (AssertionError,KeyError,IndexError,TypeError,ValueError):negative.append(label)
  else:raise AssertionError('negative accepted '+label)
 bad('forward endpoint reversed',lambda c:c['templates'][-1].__setitem__('output',I(enc(B),enc(A))))
 bad('forward endpoint falsity',lambda c:c['templates'][-1].__setitem__('output',F))
 bad('actual C2 source term changed',lambda c:c.__setitem__('ultimate_actual_filter_source_term',11454))
 bad('definition binding exchanged',lambda c:c['definitions'].__setitem__('MembersRenamedGamma10Filter',enc(A)))
 bad('new primitive rule',lambda c:c['templates'][-1]['proof'][0].__setitem__('rule','AXIOM'))
 bad('first guard deleted',lambda c:c['templates'][-1]['disequalities'].pop(0))
 bad('last guard deleted',lambda c:c['templates'][-1]['disequalities'].pop())
 mpindex=next(i for i,row in enumerate(added[0]['proof']) if row['rule']=='MP')
 bad('MP points beyond proof',lambda c:c['templates'][-1]['proof'][mpindex]['args'].__setitem__(0,10**6))
 genindex=next(i for i,row in enumerate(added[0]['proof']) if row['rule']=='GEN')
 bad('closed GEN input missing',lambda c:c['templates'][-1]['proof'][genindex]['args'].__setitem__(1,10**6))
 bad('literal parent prefix altered',lambda c:c['templates'][0].__setitem__('output',F))
 raw=(json.dumps(cert,separators=(',',':'))+'\n').encode()
 assert len(raw)<3*2**20,('artifact cap',len(raw))
 assert time.monotonic()-start<25
 destination=Path(__file__).resolve().parent
 out=destination/'native-c2-gamma10-filter-member-alpha-certificate.json';assert not out.exists();out.write_bytes(raw)
 report={'utc':datetime.now(timezone.utc).isoformat(),'status':'NATIVE_REPLAY_PASS_PENDING_INDEPENDENT_REVIEW','certificate_sha256':hashlib.sha256(raw).hexdigest(),'bytes':len(raw),'templates':len(cert['templates']),'terms':len(terms),'nodes':len(nodes),'seconds':time.monotonic()-start,'align_steps':dict(steps),'ultimate_actual_filter_source_term':ACTUAL_FILTER,'actual_gamma10_source_term':ACTUAL_GAMMA10,'negative_controls':negative,'generator_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'roots':{ss['name']:{'rows':len(ss['proof']),'guards':len(ss['disequalities']),'tree_nodes':sizes[ss['name']],'tree_depth':depths[ss['name']]} for ss in added},'scope':cert['scope'],'authoring_caps':cert['authoring_caps']}
 receipt=destination/'native-c2-gamma10-filter-member-alpha-generation.json';assert not receipt.exists();receipt.write_text(json.dumps(report,indent=2)+'\n')
 print(json.dumps(report,indent=2))
except Exception as ex:
 import traceback
 print(json.dumps({'status':'BOUNDED_STOP_NO_CERTIFICATE','error_type':type(ex).__name__,'error':str(ex)[:500],'trace':[(x.name,x.lineno) for x in traceback.extract_tb(ex.__traceback__)[-5:]],'terms':len(terms),'nodes':len(nodes),'seconds':time.monotonic()-start,'steps':dict(steps)}))
 raise SystemExit(1)

