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
A=subst(subst(subst(parse(witness,6569),22,28),6,30),7,31);B=parse(source,10080)
assert fv(A)==fv(B)=={1,28,30,31}
try:
 fwd,rev=align(A,B)
 con=[export('concreteGamma0AppForward',(),fwd,[list(p) for p in sorted(required(fwd))]),export('concreteGamma0AppReverse',(),rev,[list(p) for p in sorted(required(rev))])]
 original={'terms':copy.deepcopy(terms),'templates':copy.deepcopy(con)}
 concrete_nodes=len(nodes);concrete_terms=len(terms)
 terms=copy.deepcopy(prefix['terms']);ix={tuple(t):i for i,t in enumerate(terms)}
 ROW=T('VAR','gamma0App','row')
 @lru_cache(None)
 def mt(j):
  t=original['terms'][j]
  if t==['NUM',28]:return ROW
  return T(t[0],mt(t[1]),mt(t[2])) if t[0] in ('I','Q','R','E') else T(*t)
 added=[]
 for original_sc,name in zip(original['templates'],('gamma0AppRowToCanonical','gamma0CanonicalAppToRow')):
  sc=copy.deepcopy(original_sc);sc['name']=name;sc['parameters']=[ROW];sc['output']=mt(sc['output'])
  for k in ('guards','disequalities'):sc[k]=[[mt(a),mt(b)] for a,b in sc[k]]
  for rr in sc['proof']:
   rr['formula']=mt(rr['formula']);a=rr['args'];k=rr['rule']
   if k=='CALL':rr['args']=[a[0],[mt(i) for i in a[1]],a[2]]
   elif k=='MP':pass
   elif k=='GEN':rr['args']=[mt(a[0]),a[1]]
   elif k=='R8':rr['args']=[*[mt(i) for i in a[:4]],a[4]]
   else:rr['args']=[mt(i) for i in a]
  added.append(sc)

 # Rebuild all primitive proof rows with a genuinely symbolic row parameter.
 # Native replay below checks the universal schema; no substitution rule is added.
 assert len(added[0]['disequalities'])==len(added[1]['disequalities'])==76
 row_pairs=[[terms[x] for x in p] for p in added[0]['disequalities'] if ROW in p]
 assert {next(t[1] for t in pair if t[0]=='NUM') for pair in row_pairs}=={5,32}
 original_generics=copy.deepcopy(added)
 @lru_cache(None)
 def specialize_term(j,value):
  if j==ROW:return T('NUM',value)
  t=terms[j]
  return T(t[0],specialize_term(t[1],value),specialize_term(t[2],value)) if t[0] in ('I','Q','R','E') else T(*t)
 @lru_cache(None)
 def fresh_enc(a):
  if a[0]=='F':return T('NUM',1)
  if a[0]=='R':return T('R',T('NUM',a[1]),T('NUM',a[2]))
  if a[0]=='I':return T('I',fresh_enc(a[1]),fresh_enc(a[2]))
  assert a[0]=='Q';return T('Q',T('NUM',a[1]),fresh_enc(a[2]))
 source_ids={24:(6579,17,10098),26:(6585,12,10107),28:(6569,22,10080)}
 instances={}
 for value,(oldid,oldrow,newid) in source_ids.items():
  ao=subst(subst(subst(parse(witness,oldid),oldrow,value),6,30),7,31)
  an=parse(source,newid);oldcode,newcode=fresh_enc(ao),fresh_enc(an)
  assert fv(ao)==fv(an)=={1,value,30,31}
  instinfo={'old_clause_app_term':oldid,'actual_clause_app_term':newid,'old':oldcode,'actual':newcode,'roots':[]}
  for generic,expected in zip(original_generics,(T('I',oldcode,newcode),T('I',newcode,oldcode))):
   output=specialize_term(generic['output'],value);assert output==expected
   ds=[[specialize_term(a,value),specialize_term(b,value)] for a,b in generic['disequalities']]
   assert all(terms[a][0]==terms[b][0]=='NUM' and terms[a][1]!=terms[b][1] for a,b in ds)
   name=generic['name']+'At'+str(value)
   sc={'name':name,'parameters':[],'guards':[],'disequalities':ds,'output':output,'proof':[{'rule':'CALL','args':[generic['name'],[T('NUM',value)],[]],'formula':output}],'endpoint':0}
   added.append(sc);instinfo['roots'].append(name)
  instances[str(value)]=instinfo
 cert={**prefix,'format':'native-c2-gamma0-shared-app-v1','terms':terms,'templates':prefix['templates']+added,'roots':[ss['name'] for ss in added],'parent_certificate_sha256':PIN,'whole_witness_sha256':'ca1fa0f1cd297eeab4814eeeb9a2a0543fc9a48359e423737a4147c50411cbad','full_x0_sha256':'07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f','row_parameter':ROW,'members':[30,31],'instances':instances,'meaning':'Universally checked native App conversion at fixed members30/31 with row parameter, plus exact closed CALL instances at24,26,28. Required variable guards are row!=5 and row!=32; all other guards are true fixed numeral inequalities. No full Gamma0, P or U claim.'}
 reader=H/'review_native_r00_erasure.py';part=[]
 for st in ast.parse(reader.read_text()).body:
  if isinstance(st,ast.Assign) and isinstance(st.targets[0],ast.Tuple):break
  part.append(st)
 env={'__file__':str(reader)};exec(compile(ast.Module(body=part,type_ignores=[]),str(reader),'exec'),env);replay=env['ns']['replay']
 def checked(c):
  assert c['templates'][:97]==prefix['templates'] and c['terms'][:len(prefix['terms'])]==prefix['terms']
  assert c['instances']==instances and c['row_parameter']==ROW and c['members']==[30,31]
  assert c['roots']==[ss['name'] for ss in added]
  for idx,sc in enumerate(c['templates'][97:99]):
   assert sc['parameters']==[ROW] and sc['output']==original_generics[idx]['output']
  assert not any(r['rule']=='CODE_ALIAS_R00' for s in c['templates'] for r in s['proof'])
  return replay(c)
 done,sizes,depths,counts=checked(cert)
 negative=[]
 def bad(label,edit):
  assert time.monotonic()-start<25
  c=copy.deepcopy(cert);edit(c)
  try:checked(c)
  except (AssertionError,KeyError,IndexError,TypeError,ValueError):negative.append(label)
  else:raise AssertionError('negative accepted '+label)
 guard5=next(i for i,pair in enumerate(added[0]['disequalities']) if ROW in pair and any(terms[j]==['NUM',5] for j in pair))
 guard32=next(i for i,pair in enumerate(added[0]['disequalities']) if ROW in pair and any(terms[j]==['NUM',32] for j in pair))
 bad('remove row!=5',lambda c:c['templates'][97]['disequalities'].pop(guard5))
 bad('remove row!=32',lambda c:c['templates'][97]['disequalities'].pop(guard32))
 bad('remove symbolic parameter',lambda c:c['templates'][97].__setitem__('parameters',[]))
 bad('reverse generic endpoint',lambda c:c['templates'][97].__setitem__('output',added[1]['output']))
 bad('new primitive rule',lambda c:c['templates'][97]['proof'][0].__setitem__('rule','AXIOM'))
 mpidx=next(i for i,r in enumerate(added[0]['proof']) if r['rule']=='MP')
 bad('MP forward reference',lambda c:c['templates'][97]['proof'][mpidx]['args'].__setitem__(0,10**6))
 genidx=next(i for i,r in enumerate(added[0]['proof']) if r['rule']=='GEN')
 bad('GEN missing input',lambda c:c['templates'][97]['proof'][genidx]['args'].__setitem__(1,10**6))
 bad('wrong closed CALL row',lambda c:c['templates'][99]['proof'][0]['args'][1].__setitem__(0,T('NUM',26)))
 bad('wrong actual source App',lambda c:c['instances']['24'].__setitem__('actual_clause_app_term',10080))
 bad('literal parent changed',lambda c:c['templates'][0].__setitem__('output',T('NUM',1)))
 raw=(json.dumps(cert,separators=(',',':'))+'\n').encode();assert len(raw)<3*2**20
 assert time.monotonic()-start<25
 destination=Path(__file__).resolve().parent
 out=destination/'native-c2-gamma0-shared-app-certificate.json';assert not out.exists();out.write_bytes(raw)
 report={'utc':datetime.now(timezone.utc).isoformat(),'status':'PARAMETERIZED_NATIVE_REPLAY_PASS_PENDING_INDEPENDENT_REVIEW','certificate_sha256':hashlib.sha256(raw).hexdigest(),'bytes':len(raw),'terms':len(terms),'concrete_authoring_terms':concrete_terms,'concrete_authoring_nodes':concrete_nodes,'seconds':time.monotonic()-start,'guards_per_generic':76,'symbolic_guards':row_pairs,'rows':[len(s['proof']) for s in added],'negative_controls':negative,'generator_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'instances':instances,'scope':cert['meaning']}
 receipt=destination/'native-c2-gamma0-shared-app-generation.json';assert not receipt.exists();receipt.write_text(json.dumps(report,indent=2)+'\n')
 print(json.dumps(report,indent=2))
except Exception as e:
 import traceback
 print(json.dumps({'status':'BOUNDED_STOP_NO_CERTIFICATE','error':type(e).__name__,'detail':str(e)[:500],'trace':[(x.name,x.lineno) for x in traceback.extract_tb(e.__traceback__)[-4:]],'terms':len(terms),'nodes':len(nodes),'seconds':time.monotonic()-start}))
 raise SystemExit(1)

