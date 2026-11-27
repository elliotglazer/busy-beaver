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
QDIR=ROOT/'lanes/q-machine/viable-alternative'
u=load(QDIR/'native-old-u-four-outer-linked-certificate.json','d8c9ce30ee43a83a696dc645960584a84c5e8a29a5d1c0a3e751a51d1db8c535')
Original=parse(u,u['definitions']['AlignedOldPS'])
assert Original==subst(parse(witness,7436),40,24)
assert Original[0:2]==('Q',17) and fv(Original)=={1,24}
First=('Q',26,subst(Original[2],17,26))
assert First[2][0]=='I' and First[2][2][0:2]==('Q',20)
domain=First[2][1];q20=First[2][2]
q27=('Q',27,subst(q20[2],20,27))
Final=('Q',26,('I',domain,q27));assert fv(Final)=={1,24}
common=subst(parse(witness,7385),17,26)
inner=q27[2]
for _ in range(3):
 assert inner[0]=='I';inner=inner[2]
assert inner==common and common==subst(common,20,27)
last=common
for _ in range(10):last=last[1][2][1]
# The first parameter remains24; the SECOND parameter26 becomes101.
assert last[0:2]==('Q',24)
t=last[2][2];assert t[0:2]==('Q',25)
t=t[2][2];assert t[0]=='I' and t[2][0:2]==('Q',101)

try:
 _,f=Alpha(Original[2],17,26)
 assert nodes[f][2]==I(enc(First),enc(Original))
 _,g=Alpha(q20[2],20,27)
 assert nodes[g][2]==I(enc(q27),enc(q20))
 middle=implication_map(enc(domain),enc(q27),enc(domain),enc(q20),identity(enc(domain)),g)
 h=lift(numeral(26),middle)
 assert nodes[h][2]==I(enc(Final),enc(First))
 result=compose(h,f)
 assert nodes[result][2]==I(enc(Final),enc(Original))
 added=[export('deepPSAligned26_27ToOld17_20',(),result,[list(g) for g in sorted(required(result))])]
 for g in added[0]['disequalities']:
  x,y=[terms[t] for t in g];assert x[0]==y[0]=='NUM' and x[1]!=y[1]
 cert={**base,'format':'native-u-ps-whole-p-outer-reverse-v1','templates':prefix['templates']+added,'roots':[added[0]['name']],
 'parent_certificate_sha256':PIN,'outer_U_sha256':'d8c9ce30ee43a83a696dc645960584a84c5e8a29a5d1c0a3e751a51d1db8c535','whole_witness_sha256':'ca1fa0f1cd297eeab4814eeeb9a2a0543fc9a48359e423737a4147c50411cbad',
 'definitions':{'AlignedOldPS1163':enc(Original),'FirstOuter26P':enc(First),'MatrixAlignedOldPS26_27':enc(Final),'CommonCaptureSafeP0':enc(common)},
 'meaning':'Paid reverse outer alpha of exact U-aligned old PS1163, internal17/20 aligned to26/27. Whole input captures B26 to101. Old domains/Well/subset/P0 remain; no actualPS12236 comparison.',
 'authoring_caps':{'terms':50000,'nodes':50000,'seconds':25,'bytes':3145728}}
 reader=H/'review_native_r00_erasure.py';part=[]
 for st in ast.parse(reader.read_text()).body:
  if isinstance(st,ast.Assign) and isinstance(st.targets[0],ast.Tuple):break
  part.append(st)
 env={'__file__':str(reader)};exec(compile(ast.Module(body=part,type_ignores=[]),str(reader),'exec'),env);replay=env['ns']['replay']
 def check(c):
  assert c['templates'][:97]==prefix['templates'] and c['terms'][:len(prefix['terms'])]==prefix['terms']
  assert c['roots']==cert['roots'] and c['definitions']==cert['definitions'] and c['whole_witness_sha256']==cert['whole_witness_sha256']
  assert c['templates'][-1]['output']==I(enc(Final),enc(Original))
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
 bad('endpoint reversed',lambda c:c['templates'][-1].__setitem__('output',I(enc(Original),enc(Final))))
 bad('premature actual P claim',lambda c:c['templates'][-1].__setitem__('output',I(enc(Original),enc(parse(source,12236)))))
 bad('wrong paid support direction',lambda c:c['templates'][-1].__setitem__('output',I(enc(Original),enc(First))))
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
 out=dest/'native-u-ps-whole-p-outer-reverse-certificate.json';assert not out.exists();out.write_bytes(raw)
 report={'status':'DEEP_PS_OUTER_REVERSE_NATIVE_PASS_PENDING_REVIEW','certificate_sha256':hashlib.sha256(raw).hexdigest(),'bytes':len(raw),
 'templates':len(cert['templates']),'terms':len(terms),'nodes':len(nodes),'rows':len(added[0]['proof']),'guards':len(added[0]['disequalities']),
 'seconds':time.monotonic()-start,'negative_controls':negative,'generator_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
 'endpoint':{'old_source':7436,'paid_U_aligned_term':1163,'new_outer_labels':[26,27],'common_p0_equals_whole_substitution':True,'captured_second_parameter':101},
 'scope':cert['meaning']}
 out=dest/'native-u-ps-whole-p-outer-reverse-generation.json';assert not out.exists();out.write_text(json.dumps(report,indent=2)+'\n')
 print(json.dumps(report,indent=2))
except Exception as ex:
 import traceback
 print(json.dumps({'status':'BOUNDED_STOP_NO_CERTIFICATE','error':str(ex),'terms':len(terms),'nodes':len(nodes),'seconds':time.monotonic()-start,'trace':[(x.name,x.lineno) for x in traceback.extract_tb(ex.__traceback__)[-6:]]}))
 raise SystemExit(1)
