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
Original=parse(witness,7415);assert Original[0:2]==('Q',17)
First=('Q',24,subst(Original[2],17,24))
assert fv(Original)==fv(First)=={1,22}
assert First[2][0]=='I' and First[2][2][0:2]==('Q',20)
domain=First[2][1];q20=First[2][2]
q25=('Q',25,subst(q20[2],20,25))
Final=('Q',24,('I',domain,q25))
assert fv(Final)=={1,22}
common=subst(parse(witness,7385),17,24)
inner=q25[2];assert inner[0]=='I';inner=inner[2]
assert inner[0]=='I';inner=inner[2]
assert inner[0]=='I';inner=inner[2]
assert inner==common and common==subst(common,20,25)
# The last Gamma really contains101 and source relation24 free.
last=common
for _ in range(10):
 assert last[0]=='I' and last[2]==ff and last[1][2][0]=='I'
 last=last[1][2][1]
assert last[0:2]==('Q',101) and fv(last)=={1,24}
try:
 f,_=Alpha(Original[2],17,24)
 assert nodes[f][2]==I(enc(Original),enc(First))
 g,_=Alpha(q20[2],20,25)
 assert nodes[g][2]==I(enc(q20),enc(q25))
 middle=implication_map(enc(domain),enc(q20),enc(domain),enc(q25),identity(enc(domain)),g)
 h=lift(numeral(24),middle)
 assert nodes[h][2]==I(enc(First),enc(Final))
 result=compose(f,h)
 assert nodes[result][2]==I(enc(Original),enc(Final))
 added=[export('c2WholePBothOuter17_20To24_25',(),result,[list(g) for g in sorted(required(result))])]
 for g in added[0]['disequalities']:
  x,y=[terms[t] for t in g];assert x[0]==y[0]=='NUM' and x[1]!=y[1]
 cert={**base,'format':'native-c2-whole-p-both-outer-v1','templates':prefix['templates']+added,'roots':[added[0]['name']],
 'parent_certificate_sha256':PIN,'whole_witness_sha256':'ca1fa0f1cd297eeab4814eeeb9a2a0543fc9a48359e423737a4147c50411cbad',
 'definitions':{'OriginalP7415':enc(Original),'FirstOuter24P':enc(First),'OuterAlignedOldP24_25':enc(Final),'CommonCaptureSafeP0':enc(common)},
 'meaning':'Exact supplied old P7415 implies its actual paid outer17/20->24/25 form. First alpha includes the bound24->101 capture case. All old domains/Well/subset/P0 definitions remain. Canonical P11490 is not claimed.',
 'authoring_caps':{'terms':50000,'nodes':50000,'seconds':25,'bytes':3145728}}
 reader=H/'review_native_r00_erasure.py';part=[]
 for st in ast.parse(reader.read_text()).body:
  if isinstance(st,ast.Assign) and isinstance(st.targets[0],ast.Tuple):break
  part.append(st)
 env={'__file__':str(reader)};exec(compile(ast.Module(body=part,type_ignores=[]),str(reader),'exec'),env);replay=env['ns']['replay']
 def check(c):
  assert c['templates'][:97]==prefix['templates'] and c['terms'][:len(prefix['terms'])]==prefix['terms']
  assert c['roots']==cert['roots'] and c['definitions']==cert['definitions'] and c['whole_witness_sha256']==cert['whole_witness_sha256']
  assert c['templates'][-1]['output']==I(enc(Original),enc(Final))
  assert not any(r['rule']=='CODE_ALIAS_R00' for ss in c['templates'] for r in ss['proof'])
  return replay(c)
 done,sizes,depths,counts=check(cert)
 negative=[]
 def bad(label,edit):
  assert time.monotonic()-start<25
  c=copy.deepcopy(cert);edit(c)
  try:check(c)
  except (AssertionError,KeyError,IndexError,TypeError,ValueError):negative.append(label)
  else:raise AssertionError('negative accepted '+label)
 bad('endpoint reversed',lambda c:c['templates'][-1].__setitem__('output',I(enc(Final),enc(Original))))
 bad('premature actual P claim',lambda c:c['templates'][-1].__setitem__('output',I(enc(Original),enc(parse(source,11490)))))
 bad('unpaid support binder',lambda c:c['templates'][-1].__setitem__('output',I(enc(Original),enc(First))))
 bad('native axiom invented',lambda c:c['templates'][-1]['proof'][0].__setitem__('rule','AXIOM'))
 bad('first guard deleted',lambda c:c['templates'][-1]['disequalities'].pop(0))
 bad('last guard deleted',lambda c:c['templates'][-1]['disequalities'].pop())
 mi=next(i for i,r in enumerate(added[0]['proof']) if r['rule']=='MP')
 gi=next(i for i,r in enumerate(added[0]['proof']) if r['rule']=='GEN')
 bad('MP forward reference',lambda c:c['templates'][-1]['proof'][mi]['args'].__setitem__(0,10**6))
 bad('GEN missing proof',lambda c:c['templates'][-1]['proof'][gi]['args'].__setitem__(1,10**6))
 bad('parent prefix changed',lambda c:c['templates'][0].__setitem__('output',F))
 raw=(json.dumps(cert,separators=(',',':'))+'\n').encode()
 assert len(raw)<3*2**20 and time.monotonic()-start<25
 dest=Path(__file__).resolve().parent
 out=dest/'native-c2-whole-p-both-outer-certificate.json';assert not out.exists();out.write_bytes(raw)
 report={'status':'WHOLE_C2_P_OUTER_NATIVE_PASS_PENDING_REVIEW','certificate_sha256':hashlib.sha256(raw).hexdigest(),'bytes':len(raw),
 'templates':len(cert['templates']),'terms':len(terms),'nodes':len(nodes),'rows':len(added[0]['proof']),'guards':len(added[0]['disequalities']),
 'seconds':time.monotonic()-start,'negative_controls':negative,'generator_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
 'endpoint':{'old_source':7415,'new_outer_labels':[24,25],'common_p0_equals_whole_substitution':True,'captured_last_binder':101},
 'scope':cert['meaning']}
 out=dest/'native-c2-whole-p-both-outer-generation.json';assert not out.exists();out.write_text(json.dumps(report,indent=2)+'\n')
 print(json.dumps(report,indent=2))
except Exception as ex:
 import traceback
 print(json.dumps({'status':'BOUNDED_STOP_NO_CERTIFICATE','error':str(ex),'terms':len(terms),'nodes':len(nodes),'seconds':time.monotonic()-start,'trace':[(x.name,x.lineno) for x in traceback.extract_tb(ex.__traceback__)[-6:]]}))
 raise SystemExit(1)
