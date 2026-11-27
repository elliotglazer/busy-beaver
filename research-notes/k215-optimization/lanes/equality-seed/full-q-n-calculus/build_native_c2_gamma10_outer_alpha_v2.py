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
A=subst(parse(witness,7355),17,24);B=parse(source,11454)
assert fv(A)==fv(B)=={1,24}
@lru_cache(None)
def align_one(a,b):
 assert time.monotonic()-start<25,'time cap'
 assert fv(a)==fv(b)
 if a==b:
  steps['identity']+=1;return identity(enc(a))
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

def p_parts(c,root):
 ts=c['terms'];false=next(i for i,t in enumerate(ts) if t==['NUM',1])
 def imp(i):assert ts[i][0]=='I';return ts[i][1:]
 def allD(i):
  q=ts[i];assert q[0]=='Q';return ts[q[1]][1],imp(q[2])
 r,(dr,body)=allD(root);s,(ds,body)=allD(body)
 well,body=imp(body);sub,p0=imp(body)
 return r,s,dr,ds,well,sub,p0
def exact_p_fields(c,whole_witness=False):
 ts=c['terms'];false=next(i for i,t in enumerate(ts) if t==['NUM',1])
 def imp(i):assert ts[i][0]=='I';return ts[i][1:]
 def both(i):
  a,z=imp(i);assert z==false;a,nb=imp(a);b,z=imp(nb);assert z==false;return a,b
 def ex(i,v):
  q,z=imp(i);assert z==false;q=ts[q];assert q[0]=='Q' and ts[q[1]]==['NUM',v]
  b,z=imp(q[2]);assert z==false;return b
 if whole_witness:
  sc=next(s for s in c['templates'] if s['name']=='c2Coordinates_emptySourceHasTypedUConstantMapWitnessFixed')
  _,body=imp(sc['output']);_,body=both(ex(body,22));body=ex(body,23)
  oldpayload,_=both(body);_,body=both(oldpayload);_,body=both(body);p,_=both(body)
 else:
  body=c['roots']['X0Constant_X17']
  for v in (19,20,21):
   q=ts[body];assert q[0]=='Q' and ts[q[1]]==['NUM',v];_,body=imp(q[2])
  for _ in range(5):_,body=imp(body)
  _,body=both(ex(body,22));_,body=both(ex(body,23));_,body=both(body);p,_=both(body)
 return p
ACTUAL_P=exact_p_fields(source);OLD_P=exact_p_fields(witness,True)
assert (ACTUAL_P,OLD_P)==(11490,7415)
np=p_parts(source,ACTUAL_P);op=p_parts(witness,OLD_P)
assert np[:2]==(24,25) and op[:2]==(17,20)

def conjunction_clauses(c,j):
 ts=c['terms'];false=next(i for i,t in enumerate(ts) if t==['NUM',1])
 out=[]
 for _ in range(10):
  t=ts[j];assert t[0]=='I' and t[2]==false
  t=ts[t[1]];assert t[0]=='I';a,nb=t[1:]
  t=ts[nb];assert t[0]=='I' and t[2]==false
  out.append(a);j=t[1]
 out.append(j);return out
ACTUAL_P0=np[-1];OLD_P0=op[-1]
assert (ACTUAL_P0,OLD_P0)==(11484,7385)
ACTUAL_GAMMA10=conjunction_clauses(source,ACTUAL_P0)[10]
OLD_GAMMA10=conjunction_clauses(witness,OLD_P0)[10]
assert (ACTUAL_GAMMA10,OLD_GAMMA10)==(11454,7355)
assert A==subst(parse(witness,OLD_GAMMA10),17,24)
assert B==parse(source,ACTUAL_GAMMA10)

def ast_conjuncts(a):
 out=[]
 for _ in range(10):
  assert a[0]=='I' and a[2]==ff
  t=a[1];assert t[0]=='I' and t[2][0]=='I' and t[2][2]==ff
  out.append(t[1]);a=t[2][1]
 out.append(a);return out
common_p0=subst(parse(witness,OLD_P0),17,24)
assert A==ast_conjuncts(common_p0)[10]
assert A[0:2]==('Q',101)
assert A==('Q',101,subst(subst(parse(witness,7354),24,101),17,24))
moves=[]
def all_move(a,y,cont):
 assert a[0]=='Q' and a[2][0]=='I'
 x=a[1];moves.append([x,y]);b=subst(a[2],x,y)
 return ('Q',y,('I',b[1],cont(b[2])))
def under_imp(a,cont):
 assert a[0]=='I';return ('I',a[1],cont(a[2]))
def ex_move(a,y,cont):
 assert a[0]=='I' and a[2]==ff and a[1][0]=='Q'
 x=a[1][1];b=a[1][2];assert b[0]=='I' and b[2]==ff
 m=subst(b[1],x,y)
 assert m[0]=='I' and m[2]==ff and m[1][0]=='I'
 d=m[1][1];nr=m[1][2];assert nr[0]=='I' and nr[2]==ff
 moves.append([x,y])
 return ('I',('Q',y,('I',aa(d,cont(nr[1])),ff)),ff)
def move_outer(a):
 return all_move(a,26,lambda b:
  all_move(b,27,lambda c:
   under_imp(c,lambda d:
    all_move(d,28,lambda e:
     all_move(e,29,lambda f:
      under_imp(f,lambda g:
       ex_move(g,30,lambda h:
        ex_move(h,31,lambda i:i))))))))
ULTIMATE_TARGET=B;B=move_outer(A)
assert fv(A)==fv(B)=={1,24}
assert A!=B and B!=ULTIMATE_TARGET
assert moves==[[101,26],[25,27],[102,28],[27,29],[22,30],[23,31]],moves

try:
 fwd=align_one(A,B);assert nodes[fwd][2]==I(enc(A),enc(B))
 added=[export('oldAlignedGamma10ToOuterRenamedGamma10',(),fwd,[list(p) for p in sorted(required(fwd))])]
 for ss in added:assert all(terms[a][0]==terms[b][0]=='NUM' and terms[a][1]!=terms[b][1] for a,b in ss['disequalities'])
 cert={**base,'format':'native-c2-gamma10-outer-alpha-v1','templates':prefix['templates']+added,'roots':[ss['name'] for ss in added],'parent_certificate_sha256':PIN,'meaning':'Exact old aligned Gamma10 clause implies the intermediate clause after six paid outer binder changes. The literal actual C2 Gamma10 clause remains a separate target.', 'whole_witness_sha256':'ca1fa0f1cd297eeab4814eeeb9a2a0543fc9a48359e423737a4147c50411cbad','old_gamma10_source_term':OLD_GAMMA10,'old_p0_source_term':OLD_P0,'actual_p_source_term':ACTUAL_P,'definition_source_sha256':'07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f','definitions':{'OldAlignedP0Gamma10':enc(A),'OuterRenamedGamma10':enc(B)},'capture_safe_whole_p0_intake':True,'outer_binder_moves':moves,'ultimate_actual_gamma10_source_term':ACTUAL_GAMMA10,'actual_c2_p0_source_term':ACTUAL_P0,'authoring_caps':{'terms':50000,'proof_dag_nodes':50000,'elapsed_seconds':25,'serialized_bytes':3145728},'scope':'Only Gamma10 outer binder alpha101/25/102/27/22/23 to26/27/28/29/30/31, consuming the exact capture-safe whole-P0 input, including the full unchanged old body. Inner definition conversion to the literal actual Gamma10 target, full P and U remain separate.'}
 reader=H/'review_native_r00_erasure.py';part=[]
 for st in ast.parse(reader.read_text()).body:
  if isinstance(st,ast.Assign) and isinstance(st.targets[0],ast.Tuple):break
  part.append(st)
 env={'__file__':str(reader)};exec(compile(ast.Module(body=part,type_ignores=[]),str(reader),'exec'),env);replay=env['ns']['replay'];done,sizes,depths,counts=replay(cert)

 def checked(c):
  assert c['templates'][:len(prefix['templates'])]==prefix['templates']
  assert c['terms'][:len(prefix['terms'])]==prefix['terms']
  assert c['ultimate_actual_gamma10_source_term']==ACTUAL_GAMMA10
  assert c['actual_c2_p0_source_term']==11484
  assert c['roots']==[ss['name'] for ss in added]
  assert c['definitions']=={'OldAlignedP0Gamma10':enc(A),'OuterRenamedGamma10':enc(B)}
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
 bad('actual C2 source term changed',lambda c:c.__setitem__('ultimate_actual_gamma10_source_term',11484))
 bad('definition binding exchanged',lambda c:c['definitions'].__setitem__('OuterRenamedGamma10',enc(A)))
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
 out=destination/'native-c2-gamma10-outer-alpha-certificate.json';assert not out.exists();out.write_bytes(raw)
 report={'utc':datetime.now(timezone.utc).isoformat(),'status':'NATIVE_REPLAY_PASS_PENDING_INDEPENDENT_REVIEW','certificate_sha256':hashlib.sha256(raw).hexdigest(),'bytes':len(raw),'templates':len(cert['templates']),'terms':len(terms),'nodes':len(nodes),'seconds':time.monotonic()-start,'outer_binder_moves':moves,'align_steps':dict(steps),'actual_gamma10_source_term':ACTUAL_GAMMA10,'actual_p0_source_term':ACTUAL_P0,'negative_controls':negative,'generator_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'roots':{ss['name']:{'rows':len(ss['proof']),'guards':len(ss['disequalities']),'tree_nodes':sizes[ss['name']],'tree_depth':depths[ss['name']]} for ss in added},'scope':cert['scope'],'authoring_caps':cert['authoring_caps']}
 receipt=destination/'native-c2-gamma10-outer-alpha-generation.json';assert not receipt.exists();receipt.write_text(json.dumps(report,indent=2)+'\n')
 print(json.dumps(report,indent=2))
except Exception as ex:
 import traceback
 print(json.dumps({'status':'BOUNDED_STOP_NO_CERTIFICATE','error_type':type(ex).__name__,'error':str(ex)[:500],'trace':[(x.name,x.lineno) for x in traceback.extract_tb(ex.__traceback__)[-5:]],'terms':len(terms),'nodes':len(nodes),'seconds':time.monotonic()-start,'steps':dict(steps)}))
 raise SystemExit(1)

