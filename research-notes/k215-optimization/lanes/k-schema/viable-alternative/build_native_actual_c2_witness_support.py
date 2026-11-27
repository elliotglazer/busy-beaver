"""Concrete C2 witness support-field conversion with both domain coordinates."""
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
old=load(W/'review/q218-u-integration/native-empty-source-typed-u-constant-map-certificate.json','32968b6cfcc4972141ecd02636ae3c2d004b4a02dab300dca65abe5e38be700a')
source=load(H/'x0-full-definition-block-v1.json','07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f')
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
def inspect(c):
 st=c['terms'];F0=next(i for i,t in enumerate(st) if t==['NUM',1])
 def imp(j):
  t=st[j];assert t[0]=='I';return t[1],t[2]
 def both(j):
  q,f=imp(j);assert f==F0;a,nb=imp(q);b,f=imp(nb);assert f==F0;return a,b
 def ex(j,z):
  q,f=imp(j);assert f==F0;t=st[q];assert t[0]=='Q' and st[t[1]]==['NUM',z];b,f=imp(t[2]);assert f==F0;return b
 def allD(j,z):
  t=st[j];assert t[0]=='Q' and st[t[1]]==['NUM',z];return imp(t[2])
 return imp,both,ex,allD
imp0,both0,ex0,all0=inspect(old)
source_d3,ex14=both0(old['definitions']['Constant_row_body']);support=ex0(ex14,14)
old_support,_=both0(support);assert old_support==old['definitions']['PUEmptyClass_support_body']
source_d14,rest=both0(old_support);source_well,rest=both0(rest)
assert (source_d3,source_d14,source_well)==(6544,6548,6563)
imp1,both1,ex1,all1=inspect(source);j=source['roots']['X0Constant_X17']
for z in (19,20,21):_,j=all1(j,z)
for _ in range(5):_,j=imp1(j)
target_d22,j=both1(ex1(j,22));target_d23,j=both1(ex1(j,23));target_well,j=both1(j)
assert target_well==9646
old_fields=[subst(subst(parse(old,r),3,22),14,23) for r in (source_d3,source_d14,source_well)]
new_fields=[parse(source,r) for r in (target_d22,target_d23,target_well)]
def conjunction(a,b):return ('I',('I',a,('I',b,('F',))),('F',))
A=conjunction(old_fields[0],conjunction(old_fields[1],old_fields[2]))
B=conjunction(new_fields[0],conjunction(new_fields[1],new_fields[2]))
assert fv(A)==fv(B)=={1,22,23}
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
 assert time.monotonic()-start<25,'time cap'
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
 added=[export('fixedC2WitnessSupportToActualSupport',(),f,[list(p) for p in sorted(required(f))])]
 for sc in added:assert all(terms[a][0]==terms[b][0]=='NUM' and terms[a][1]!=terms[b][1] for a,b in sc['disequalities'])
 cert={**base,'format':'native-actual-c2-witness-support-v1','templates':prefix['templates']+added,'roots':[sc['name'] for sc in added],'parent_certificate_sha256':PIN,'definitions':{'OldType22_23':enc(A),'ActualC2Type22_23':enc(B),'OldDomain22':enc(old_fields[0]),'OldDomain23':enc(old_fields[1]),'OldWell22_23':enc(old_fields[2]),'ActualC2Domain22':enc(new_fields[0]),'ActualC2Domain23':enc(new_fields[1]),'ActualC2Well22_23':enc(new_fields[2])},'meaning':'Actual constant-witness D3/D14/Well(3,14) source fields specialized to22/23 imply the exact C2 D22/D23/Well fields. Fully rebuilt native binding conversion; no P/U or whole witness mapping claim.'}
 reader=H/'review_native_empty_relation_steps.py';env={'__file__':str(reader)};exec(compile(reader.read_text().split('SUBPIN=')[0],str(reader),'exec'),env)
 done,sizes,depths,counts=env['ns']['replay'](cert)
 raw=(json.dumps(cert,separators=(',',':'))+'\n').encode();assert len(raw)<3145728,('artifact cap',len(raw))
 out=H/'native-actual-c2-witness-support-certificate.json';assert not out.exists();out.write_bytes(raw)
 report={'utc':datetime.now(timezone.utc).isoformat(),'status':'NATIVE_REPLAY_PASS_PENDING_INDEPENDENT_REVIEW','certificate_sha256':hashlib.sha256(raw).hexdigest(),'bytes':len(raw),'terms':len(terms),'nodes':len(nodes),'seconds':time.monotonic()-start,'align_steps':dict(steps),'roots':{s['name']:{'rows':len(s['proof']),'guards':len(s['disequalities']),'tree_nodes':sizes[s['name']],'tree_depth':depths[s['name']]} for s in added},'generator_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
except (AssertionError,RecursionError) as err:
 report={'utc':datetime.now(timezone.utc).isoformat(),'status':'BOUNDED_ATTEMPT_STOPPED_NO_CERTIFICATE','error':str(err),'terms':len(terms),'nodes':len(nodes),'seconds':time.monotonic()-start,'align_steps':dict(steps),'generator_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
out=H/'native-actual-c2-witness-support-generation.json';assert not out.exists();out.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report,indent=2))
