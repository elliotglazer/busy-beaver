"""Bounded actual old-App to hygienic-App native binding conversion."""
from pathlib import Path
from functools import lru_cache,wraps
from collections import Counter
from datetime import datetime,timezone
import ast,copy,json,hashlib,time
H=Path(__file__).resolve().parent;W=H.parents[2];M=W/'lanes/logical-basis/bb195-metatheory'
PIN='65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c'
p=H/'native-neighborhood-probe-change-certificate.json';assert hashlib.sha256(p.read_bytes()).hexdigest()==PIN
base=json.loads(p.read_text());prefix=copy.deepcopy(base);terms=base['terms'];ix={tuple(t):i for i,t in enumerate(terms)};schemas={s['name']:s for s in base['templates']};nodes=[];ni={};hypid=0
builder=M/'native-atom-alpha.py'
assert hashlib.sha256(builder.read_bytes()).hexdigest()=='903964497198d751e46b9713f073b5d3e7431f8abd6f274671bd614695302c8f'
exec(compile(ast.Module(body=[n for n in ast.parse(builder.read_text()).body if isinstance(n,ast.FunctionDef)],type_ignores=[]),str(builder),'exec'))
F=T('NUM',1);ZERO=T('NUM',0)
driver=H/'build_native_recursive_example.py';assert hashlib.sha256(driver.read_bytes()).hexdigest()=='03b85864995b80f6248d2ae93c03b2bc5b3f4ea2aa587be18bf1f2ce9fddb5b3'
stack=[];trace=[];branches=Counter()
exec(compile(ast.Module(body=[n for n in ast.parse(driver.read_text()).body if isinstance(n,ast.FunctionDef)],type_ignores=[]),str(driver),'exec'))
req=M/'build-native-empty-row-supported-well.py'
exec(compile(ast.Module(body=[n for n in ast.parse(req.read_text()).body if isinstance(n,ast.FunctionDef) and n.name=='required'],type_ignores=[]),str(req),'exec'))

def load(p,pin):
 raw=p.read_bytes();assert hashlib.sha256(raw).hexdigest()==pin;return json.loads(raw)
old=load(M/'native-empty-supported-row-certificate.json','abbc0db5586b933b23d1b152f59800dec8d35baa8a1c7ba9749fcd3c16c0af1b')
new=load(H/'supported-definition-block-v1.json','9b64826ed2c0740d59a9d8cb938f51f5dd06cd98d6762f9009c87f77f273743c')
def parse(c,root):
 ts=c['terms']
 @lru_cache(None)
 def go(j):
  t=ts[j]
  if t[0]=='NUM':assert t[1]==1;return ('F',)
  if t[0]=='I':return ('I',go(t[1]),go(t[2]))
  if t[0]=='R':
   assert ts[t[1]][0]==ts[t[2]][0]=='NUM' and ts[t[1]][1]>0 and ts[t[2]][1]>0
   return ('R',ts[t[1]][1],ts[t[2]][1])
  assert t[0]=='Q' and ts[t[1]][0]=='NUM' and ts[t[1]][1]>0
  return ('Q',ts[t[1]][1],go(t[2]))
 return go(root)
A=parse(old,old['definitions']['App_ruv']);B=parse(new,new['roots']['App_row_uv'])
assert fv(A)==fv(B)=={1,3,6,7}
ff=('F',)
def aa(a,b):return ('I',('I',a,('I',b,ff)),ff)
def iff(a,b):return aa(('I',a,b),('I',b,a))
def nb(p,x,y):return aa(('Q',p,iff(('R',x,p),('R',y,p))),('Q',p,iff(('R',p,x),('R',p,y))))
@lru_cache(None)
def parse_nb(a,p):
 try:
  q=a[1][1];r=q[2][1][1][1];s=q[2][1][1][2]
  if q[0]=='Q' and q[1]==p and r[0]=='R' and s[0]=='R' and r[2]==p and s[2]==p:
   x,y=r[1],s[1]
   if a==nb(p,x,y):return x,y
 except (IndexError,TypeError):pass
 return None

start=time.monotonic();steps=Counter()
def implication_map(a,b,c,d,back_a,fwd_b):
 h=hyp(I(a,b));x=hyp(c)
 return abstract(h,abstract(x,mp(fwd_b,mp(h,mp(back_a,x)))))
@lru_cache(None)
def align(a,b):
 assert time.monotonic()-start<10,'time cap'
 assert fv(a)==fv(b)
 if a==b:
  steps['identity']+=1;p=identity(enc(a));return p,p
 pair=parse_nb(a,100)
 if pair is not None and b==nb(4096,*pair):
  steps['probe_call']+=1;return call('neighborhoodProbe100To4096',*[numeral(x) for x in pair]),call('neighborhoodProbe4096To100',*[numeral(x) for x in pair])
 assert a[0]==b[0]
 if a[0]=='I':
  steps['implication']+=1;af,ar=align(a[1],b[1]);bf,br=align(a[2],b[2])
  return implication_map(enc(a[1]),enc(a[2]),enc(b[1]),enc(b[2]),ar,bf),implication_map(enc(b[1]),enc(b[2]),enc(a[1]),enc(a[2]),af,br)
 assert a[0]=='Q'
 x,c=a[1:];y,d=b[1:]
 if x==y:
  steps['same_binder']+=1;f,r=align(c,d);return lift(numeral(x),f),lift(numeral(x),r)
 steps['changed_binder']+=1
 assert y not in fv(c)-{x}
 af,ar=Alpha(c,x,y);cc=subst(c,x,y);f,r=align(cc,d)
 return compose(af,lift(numeral(y),f)),compose(lift(numeral(y),r),ar)

try:
 f,r=align(A,B);assert nodes[f][2]==I(enc(A),enc(B)) and nodes[r][2]==I(enc(B),enc(A))
 added=[export('fixedAppToHygienicApp',(),f,[list(p) for p in sorted(required(f))]),export('hygienicAppToFixedApp',(),r,[list(p) for p in sorted(required(r))])]
 for s in added:assert all(terms[a][0]==terms[b][0]=='NUM' and terms[a][1]!=terms[b][1] for a,b in s['disequalities'])
 cert={**base,'format':'native-fixed-app-hygienic-alpha-v1','templates':prefix['templates']+added,'roots':[s['name'] for s in added],'parent_certificate_sha256':PIN,'definitions':{'old_App':enc(A),'new_App':enc(B)},'meaning':'Actual closed native directions between old109 App(row3,6,7) and the hygienic supported definition at the identical free labels.'}
 reader=H/'review_native_empty_relation_steps.py';env={'__file__':str(reader)};exec(compile(reader.read_text().split('SUBPIN=')[0],str(reader),'exec'),env)
 done,sizes,depths,counts=env['ns']['replay'](cert)
 files=[]
 for one,filename in zip(added,['native-fixed-app-to-hygienic-certificate.json','native-hygienic-app-to-fixed-certificate.json']):
  separate={**cert,'templates':prefix['templates']+[one],'roots':[one['name']]}
  env['ns']['replay'](separate)
  raw=(json.dumps(separate,separators=(',',':'))+'\n').encode();assert len(raw)<1048576,('single-direction artifact cap',len(raw))
  out=H/filename;assert not out.exists();out.write_bytes(raw)
  files.append({'name':filename,'sha256':hashlib.sha256(raw).hexdigest(),'bytes':len(raw),'root':one['name'],'rows':len(one['proof']),'guards':len(one['disequalities']),'tree_nodes':sizes[one['name']],'tree_depth':depths[one['name']]})
 report={'utc':datetime.now(timezone.utc).isoformat(),'status':'TWO_NATIVE_DIRECTIONS_REPLAY_PASS_PENDING_REVIEW','files':files,'terms':len(terms),'nodes':len(nodes),'seconds':time.monotonic()-start,'align_steps':dict(steps),'generator_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
except (AssertionError,RecursionError) as err:
 report={'utc':datetime.now(timezone.utc).isoformat(),'status':'BOUNDED_ATTEMPT_STOPPED_NO_CERTIFICATE','error':str(err),'terms':len(terms),'nodes':len(nodes),'seconds':time.monotonic()-start,'align_steps':dict(steps),'generator_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
out=H/'native-fixed-app-hygienic-split-generation.json';assert not out.exists();out.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report,indent=2))
