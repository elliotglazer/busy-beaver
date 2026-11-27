"""One exact quantified support20-to21 consumer; no outer PS or U lift."""
from pathlib import Path
from functools import lru_cache
from datetime import datetime,timezone
import ast,copy,hashlib,json,time
H=Path(__file__).resolve().parent;W=H.parents[2];E=W/'lanes/equality-seed/full-q-n-calculus';K=W/'lanes/k-schema/viable-alternative';START=time.monotonic()
def load(p,pin):
 raw=p.read_bytes();assert len(raw)<3*1048576 and hashlib.sha256(raw).hexdigest()==pin;return json.loads(raw)
PINS={'transport':'6e379937e5cb085dea53ce8c0297bfbff3f940c9470f2fc360456469a459133b','target_vacuity':'67aaa1bfdc4325d1eb1aa18d055dfc72c7d7e822d56c3e8dd932f5aaf11524e6','source_vacuity':'88cc870011694c9d1ca10df15e57ddcaccb6d1f57bcb9bef661ce93e79f68a9a','ops':'65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c'}
PATHS={key:H/('native-old-side-ps-support20-to21-'+name+'-certificate.json')for key,name in [('transport','transport'),('target_vacuity','target-vacuity'),('source_vacuity','source-vacuity')]};PATHS['ops']=K/'native-neighborhood-probe-change-certificate.json'
ROOTS={'transport':'oldSidePSSupport20To21ConditionalTransport','target_vacuity':'oldSidePSSupport20To21TargetVacuity','source_vacuity':'oldSidePSSupport20To21SourceVacuity'}
REVIEWS={'transport':('old-side-ps-support-transport-independent-review.txt','9030db9348dbe6af2d17b6394e17c73226244a3d626f90bc0d9d43b3def29390','old-side-ps-support-transport-independent-check.json','2277d70179f30231c779065954720e81f5fd2b78891f87fb3fdcb04b3bf7ab4d'),'target_vacuity':('old-side-ps-support-target-vacuity-independent-review.txt','2e5a27729a8e0788375e4ee32da2c0286bbbe05c25ae6e2f4ce163572b8cf83a','old-side-ps-support-target-vacuity-independent-check.json','eaaa823ae0e45441d462e2956a84fae49bd76a974886ce89ea038c2364e264c9'),'source_vacuity':('old-side-ps-support-source-vacuity-independent-review.txt','0382987b017935cbd534d071f46485f9047098b1bb37d1b22d5464108b01d1e2','old-side-ps-support-source-vacuity-independent-check.json','6b7b1765a3196ea0e9dc3b52f520b7ed7cb4cfc6a122d2b37e239dd2895ee870')}
# These are administrative gates only. Logical imports below come from native replay.
for key,(rn,rh,cn,ch)in REVIEWS.items():
 assert hashlib.sha256((E/rn).read_bytes()).hexdigest()==rh
 r=load(E/cn,ch);assert r['status']=='INDEPENDENT_FINITE_NATIVE_PASS'and r['certificate_sha256']==PINS[key]
SP='aad3dff012c6e2880ed106a918fa395ba8803a1b587e8118b1d8851fae1213e6';source=load(E/'native-whole-c2-u-specialization22-to27-linked-certificate.json',SP)
tt=source['terms'];ff=tt.index(['NUM',1])
def si(j):assert tt[j][0]=='I';return tt[j][1:]
def sa(j,z):assert tt[j][0]=='Q'and tt[tt[j][1]]==['NUM',z];return si(tt[j][2])
old,_=si(source['definitions']['CaptureSafeFree27Instance']);_,j=sa(old,40);_,j=sa(j,41);_,j=si(j);ps,_=si(j);assert ps==1071
_,q=sa(ps,17);assert q==1069 and tt[q][0]=='Q'and tt[tt[q][1]]==['NUM',20];body_id=tt[q][2];assert body_id==1068
_,j=si(body_id);_,j=si(j);_,p0_id=si(j);assert p0_id==1065
@lru_cache(None)
def parse(j):
 t=tt[j]
 if t[0]=='NUM':assert t[1]==1;return('F',)
 if t[0]=='I':return('I',parse(t[1]),parse(t[2]))
 if t[0]=='R':assert all(tt[k][0]=='NUM'and tt[k][1]>0 for k in t[1:]);return('R',tt[t[1]][1],tt[t[2]][1])
 assert t[0]=='Q'and tt[t[1]][0]=='NUM'and tt[t[1]][1]>0;return('Q',tt[t[1]][1],parse(t[2]))
@lru_cache(None)
def fv(a):
 if a[0]=='F':return frozenset()
 if a[0]=='R':return frozenset(a[1:])
 if a[0]=='I':return fv(a[1])|fv(a[2])
 return fv(a[2])-{a[1]}
@lru_cache(None)
def labels(a):
 if a[0]=='F':return frozenset()
 if a[0]=='R':return frozenset(a[1:])
 if a[0]=='I':return labels(a[1])|labels(a[2])
 return labels(a[2])|{a[1]}
captures=[]
@lru_cache(None)
def sub(a,x,y):
 if x==y or x not in fv(a):return a
 if a[0]=='R':return('R',*(y if z==x else z for z in a[1:]))
 if a[0]=='I':return('I',sub(a[1],x,y),sub(a[2],x,y))
 z,b=a[1:]
 if z==x:return a
 if z==y:
  fresh=max(labels(b)|{x,y})+1;captures.append([z,fresh]);b=sub(b,z,fresh);z=fresh
 return('Q',z,sub(b,x,y))
C=parse(body_id);CP=sub(C,20,21);P0=parse(p0_id)
assert fv(C)=={1,17,20,40}and fv(CP)=={1,17,21,40}and 21 not in fv(C)and 20 not in labels(CP)
assert 20 not in labels(P0)and sub(P0,20,21)==P0 and captures==[]
assert C[2][2][2]==P0 and CP[2][2][2]==P0
terms=[];ix={}
def mk(*t):
 if t not in ix:assert len(terms)<50000 and time.monotonic()-START<25;ix[t]=len(terms);terms.append(list(t))
 return ix[t]
N=lambda n:mk('NUM',n);I=lambda a,b:mk('I',a,b);Q=lambda z,a:mk('Q',N(z),a);EE=lambda x,y:mk('E',N(x),N(y));F=N(1)
@lru_cache(None)
def enc(a):
 if a[0]=='F':return F
 if a[0]=='R':return mk('R',N(a[1]),N(a[2]))
 if a[0]=='Q':return Q(a[1],enc(a[2]))
 return I(enc(a[1]),enc(a[2]))
def it(c,j,args=()):
 mapping=dict(args)
 @lru_cache(None)
 def go(k):
  if k in mapping:return mapping[k]
  t=c['terms'][k]
  if t[0]in('NUM','VAR'):return mk(*t)
  return mk(t[0],go(t[1]),go(t[2]))
 return go(j)
def local(c):
 out=[]
 for j,t in enumerate(c['terms']):
  if t[0]=='NUM':assert type(t[1])is int and t[1]>=0;out.append(N(t[1]))
  else:assert t[0]in('I','Q','R','E')and all(type(v)is int and 0<=v<j for v in t[1:]);out.append(mk(t[0],out[t[1]],out[t[2]]))
 return out
def imp(j):assert terms[j][0]=='I';return terms[j][1:]
A=enc(C);B=enc(CP);EQ=EE(21,20);QA=Q(20,A);QB=Q(21,B);GOAL=I(QA,QB)
DEFS={'SourceBodyC1068':A,'CaptureSafeTargetBody':B,'UnchangedSourceP0':enc(P0),'SourceQuantifiedQ20':QA,'TargetQuantifiedQ21':QB}
parents={key:load(PATHS[key],pin)for key,pin in PINS.items()}
reader=H/'check-native-library-q218.py';RP='b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750';assert hashlib.sha256(reader.read_bytes()).hexdigest()==RP;bd=[]
for st in ast.parse(reader.read_text()).body:
 if isinstance(st,ast.Assign)and isinstance(st.targets[0],ast.Tuple):break
 bd.append(st)
env={'__file__':str(reader)};exec(compile(ast.Module(body=bd,type_ignores=[]),str(reader),'exec'),env);replay=env['ns']['replay'];checked={};native=[]
for key,c in parents.items():
 assert c['source_pin']=='70cfd2c7fb18e49ac47d0e2ce9b578f4d3ef69943a8bad1efd72d167cea5ddfd'
 if key!='ops':
  assert c['templates'][:97]==parents['ops']['templates']and c['terms'][:len(parents['ops']['terms'])]==parents['ops']['terms']and c['source_specialization_sha256']==SP
  assert it(c,c['definitions']['SourceBody'])==A and it(c,c['definitions']['TargetBody'])==B and it(c,c['definitions']['UnchangedSourceP0'])==enc(P0)
 done,sizes,depths,counts=replay(c);assert not counts.get('CODE_ALIAS_R00',0);checked[key]=done;native.append({'alias':key,'sha256':PINS[key],'templates':len(done)})
ALLOWED={(k,n)for k,n in ROOTS.items()}|{('ops',n)for n in('exchange','nativeSpecializationQuantifiedInputs','nativeAlphaLiftQuantifiedInputs')}
instances=[]
def callformula(alias,name,args,record=False):
 assert(alias,name)in ALLOWED
 s=checked[alias][name];assert not s['guards']and len(args)==len(s['parameters']);mapping=tuple(zip(s['parameters'],args));guards=[]
 for u,v in s['disequalities']:
  a,b=terms[it(parents[alias],u,mapping)],terms[it(parents[alias],v,mapping)];assert a[0]==b[0]=='NUM'and a[1]!=b[1];guards.append([a[1],b[1]])
 if record:instances.append({'parent':alias,'export':name,'guards':guards})
 return it(parents[alias],s['output'],mapping)
assert callformula('transport',ROOTS['transport'],())==I(EQ,I(A,B))
assert callformula('target_vacuity',ROOTS['target_vacuity'],())==I(B,Q(20,B))
assert callformula('source_vacuity',ROOTS['source_vacuity'],())==I(A,Q(21,A))
rows=[]
def add(rule,args,f,**kw):rows.append({'rule':rule,'args':list(args),'formula':f,**kw});return len(rows)-1
def call(alias,name,args=()):return add('CALL',args,callformula(alias,name,tuple(args)),parent=alias,export=name)
def mp(p,q):a,b=imp(rows[p]['formula']);assert a==rows[q]['formula'];return add('MP',(p,q),b)
def gen(z,p):return add('GEN',(N(z),p),Q(z,rows[p]['formula']))
r0=call('transport',ROOTS['transport']);r1=call('ops','exchange',(EQ,A,B));r2=mp(r1,r0);r3=gen(20,r2)
r4=call('target_vacuity',ROOTS['target_vacuity']);r5=gen(20,r4)
r6=call('ops','nativeSpecializationQuantifiedInputs',(N(20),N(21),A,B));r7=mp(r6,r3);r8=mp(r7,r5);assert rows[r8]['formula']==I(QA,B)
r9=call('source_vacuity',ROOTS['source_vacuity']);r10=gen(20,r9);r11=gen(21,r8)
r12=call('ops','nativeAlphaLiftQuantifiedInputs',(N(20),N(21),A,B));r13=mp(r12,r10);r14=mp(r13,r11);assert r14==14 and rows[r14]['formula']==GOAL
cert={'format':'exact-old-side-ps-quantified-support-alpha-v1','parent_pins':PINS,'source_specialization_sha256':SP,'source_positions':{'source_PS':1071,'selected_Q20':1069,'source_body':1068,'unchanged_P0':1065},'review_gates':REVIEWS,'terms':copy.deepcopy(terms),'definitions':DEFS,'proof':rows,'endpoint':14,'output':GOAL,'meaning':'Actual Q20 C1068 -> Q21 S(C1068,20,21), with unchanged P0. Three closed finite native inputs and existing quantifier templates are consumed. No outerD17/Q17 lift, P0 comparison, fullPS or U theorem.'}
def check(c,record=False):
 assert time.monotonic()-START<25
 assert c['format']==cert['format']and c['parent_pins']==PINS and c['source_specialization_sha256']==SP and c['source_positions']==cert['source_positions']and {k:list(v)for k,v in c['review_gates'].items()}=={k:list(v)for k,v in REVIEWS.items()}
 cm=local(c);assert{k:cm[v]for k,v in c['definitions'].items()}==DEFS
 done=[];gens=[];calls=[]
 for j,r in enumerate(c['proof']):
  if r['rule']=='CALL':
   f=callformula(r['parent'],r['export'],tuple(cm[a]for a in r['args']),record);calls.append((j,r['parent'],r['export']))
  elif r['rule']=='MP':
   p,q=r['args'];assert type(p)is type(q)is int and 0<=p<j and 0<=q<j;a,f=imp(done[p]);assert a==done[q]
  else:
   assert r['rule']=='GEN';z,p=r['args'];assert type(p)is int and 0<=p<j and terms[cm[z]][0]=='NUM';f=mk('Q',cm[z],done[p]);gens.append((j,terms[cm[z]][1],p))
  assert f==cm[r['formula']];done.append(f)
 assert len(done)==15 and c['endpoint']==14 and cm[c['output']]==done[14]==GOAL
 assert gens==[(3,20,2),(5,20,4),(10,20,9),(11,21,8)]and done[8]==I(QA,B)
 assert calls==[(0,'transport',ROOTS['transport']),(1,'ops','exchange'),(4,'target_vacuity',ROOTS['target_vacuity']),(6,'ops','nativeSpecializationQuantifiedInputs'),(9,'source_vacuity',ROOTS['source_vacuity']),(12,'ops','nativeAlphaLiftQuantifiedInputs')]
 return done[-1]
check(cert,True);negative=[]
def put(c,j):
 ix2={tuple(t):k for k,t in enumerate(c['terms'])}
 @lru_cache(None)
 def go(v):
  t=terms[v];z=tuple(t)if t[0]=='NUM'else(t[0],go(t[1]),go(t[2]))
  if z not in ix2:ix2[z]=len(c['terms']);c['terms'].append(list(z))
  return ix2[z]
 return go(j)
def reject(name,edit):
 bad=copy.deepcopy(cert);edit(bad)
 try:check(bad)
 except(AssertionError,KeyError,IndexError,TypeError,ValueError):negative.append(name)
 else:raise AssertionError(('accepted malformed consumer',name))
reject('receipt used as native export',lambda c:c['proof'][0].__setitem__('export','review_PASS'))
reject('new alpha rule',lambda c:c['proof'][0].__setitem__('rule','ALPHA'))
reject('open HYP',lambda c:c['proof'][0].__setitem__('rule','HYP'))
reject('self MP',lambda c:c['proof'][2]['args'].__setitem__(0,2))
reject('open GEN',lambda c:c['proof'][3]['args'].__setitem__(1,3))
reject('wrong GEN21',lambda c:c['proof'][11]['args'].__setitem__(0,put(c,N(20))))
reject('wrong specialization label',lambda c:c['proof'][6]['args'].__setitem__(1,put(c,N(20))))
reject('source vacuity replaced by target',lambda c:c['proof'][9].update(parent='target_vacuity',export=ROOTS['target_vacuity']))
reject('missing target-vacuity consumption',lambda c:c['proof'][8]['args'].__setitem__(1,3))
reject('reversed source E',lambda c:c['proof'][1]['args'].__setitem__(0,put(c,EE(20,21))))
reject('wrong native parent pin',lambda c:c['parent_pins'].__setitem__('transport','0'*64))
reject('wrong source body position',lambda c:c['source_positions'].__setitem__('source_body',1065))
reject('source body changed to P0',lambda c:c['definitions'].__setitem__('SourceBodyC1068',put(c,enc(P0))))
for name,f in [('unconditional quantified target',QB),('reverse quantified arrow',I(QB,QA)),('unquantified target overclaim',I(A,B))]:reject(name,lambda c,f=f:c.__setitem__('output',put(c,f)))
# This explicitly replays a corrupted actual input rather than relying on its receipt.
bad=copy.deepcopy(parents['source_vacuity']);bad['templates'][-1]['disequalities'].pop(20)
try:replay(bad)
except(AssertionError,KeyError,IndexError,TypeError,ValueError):negative.append('invalid source-vacuity parent proof')
else:raise AssertionError('native input corruption accepted')
raw=(json.dumps(cert,separators=(',',':'))+'\n').encode();assert len(raw)<3*1048576 and len(terms)<50000 and time.monotonic()-START<25 and len(negative)==17
output_path=H/'native-old-side-ps-support-alpha-linked-certificate.json'
if output_path.exists():assert output_path.read_bytes()==raw
else:
 with output_path.open('xb')as f:f.write(raw)
assert check(load(output_path,hashlib.sha256(raw).hexdigest()))==GOAL
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'FINITE_NATIVE_QUANTIFIED_SUPPORT_ALPHA_PASS_PENDING_INDEPENDENT_REVIEW','certificate_sha256':hashlib.sha256(raw).hexdigest(),'generator_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'bytes':len(raw),'serialized_terms':len(cert['terms']),'working_terms':len(terms),'native_libraries':native,'current_review_gates':REVIEWS,'source_positions':cert['source_positions'],'free_labels':[1,17,40],'P0_unchanged':True,'capture_events':captures,'rows':15,'saved_JSON_readback':True,'closed_GENs':[[3,20,2],[5,20,4],[10,20,9],[11,21,8]],'actual_CALL_guard_instances':instances,'negative_controls':negative,'seconds':time.monotonic()-START,'scope':'One quantified support-alpha arrow. No outer PS lift, P0/PS/U construction, cloud action or kernel claim.'}
with(H/'native-old-side-ps-support-alpha-linked-v2-check.json').open('x',encoding='utf-8')as f:f.write(json.dumps(report,indent=2)+'\n')
print(json.dumps({k:v for k,v in report.items()if k not in('current_review_gates','actual_CALL_guard_instances')},indent=2))
