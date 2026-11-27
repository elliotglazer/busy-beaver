"""Small independently replayable native AX/MP proof-template certificate.
CALL only instantiates an earlier verified finite template; it is not a
native proof rule. R8 inequalities have explicit constructor/guard paths.
"""
from pathlib import Path
import re,json,hashlib,copy
from functools import lru_cache
from datetime import datetime,timezone
HERE=Path(__file__).resolve().parent;ROOT=HERE.parents[2]
SRC=ROOT/'lanes/bb196-lean-build/pa196/M6/Logic/RestrictedImplication.lean'
TERMS=[];INDEX={};SPECS={};CHECKED={}
def term(k,*args):
 t=(k,*args)
 if t not in INDEX:
  assert len(TERMS)<10000
  INDEX[t]=len(TERMS);TERMS.append(list(t))
 return INDEX[t]
def I(a,b):return term('I',a,b)
def Q(x,a):return term('Q',x,a)
def rho(a,b,c,u):return I(I(I(c,u),a),I(I(a,c),I(b,c)))
@lru_cache(None)
def path(u,a):
 if u==a:return ''
 f=TERMS[a]
 if f[0]=='I':
  for j,ch in ((1,'L'),(2,'R')):
   p=path(u,f[j])
   if p is not None:return ch+p
 return None
def order(u,a,guards):
 p=path(u,a)
 if p is not None:return ['path',p]
 for j,(v,w) in enumerate(guards):
  p,q=path(u,v),path(w,a)
  if p is not None and q is not None:return ['guard',j,p,q]
 raise AssertionError(('unproved order',u,a,guards))
def inst(t,mapping):
 if t in mapping:return mapping[t]
 f=TERMS[t]
 if f[0] in ('I','Q'):return term(f[0],inst(f[1],mapping),inst(f[2],mapping))
 return t
class Builder:
 def __init__(self,guards):self.guards=guards;self.rows=[]
 def emit(self,k,args,out):
  self.rows.append({'rule':k,'args':args,'formula':out});return len(self.rows)-1
 def mp(self,p,q):
  f=TERMS[self.rows[p]['formula']]
  assert f[0]=='I' and f[1]==self.rows[q]['formula']
  return self.emit('MP',[p,q],f[2])
 def r8(self,a,b,c,u):return self.emit('R8',[a,b,c,u,order(u,a,self.guards)],rho(a,b,c,u))
 def call(self,name,args):
  s=CHECKED[name];mapping=dict(zip(s['parameters'],args));assert len(args)==len(s['parameters'])
  gs=[[inst(u,mapping),inst(a,mapping)] for u,a in s['guards']]
  proofs=[order(u,a,self.guards) for u,a in gs]
  return self.emit('CALL',[name,list(args),proofs],inst(s['output'],mapping))
def tokens(s):return re.findall(r'[A-Za-z_][A-Za-z0-9_.]*|\u27f9|[()]',s)
class Parser:
 def __init__(self,ts,env,builder=None):self.ts=ts;self.i=0;self.env=env;self.builder=builder
 def take(self,t=None):
  s=self.ts[self.i];self.i+=1
  if t is not None:assert s==t,(s,t)
  return s
 def atom(self):
  if self.ts[self.i]=='(':
   self.take('(');a=self.form();self.take(')');return a
  return self.env[self.take()]
 def form(self):
  a=self.atom()
  if self.i<len(self.ts) and self.ts[self.i]=='\u27f9':self.take();return I(a,self.form())
  return a
 def skip(self):
  if self.take()=='(':
   depth=1
   while depth:
    t=self.take();depth+=(t=='(')-(t==')')
 def proof(self):
  if self.ts[self.i]=='(':
   self.take();v=self.proof();self.take(')');return v
  name=self.take()
  if name=='rules.mp':return self.builder.mp(self.proof(),self.proof())
  if name=='rules.row':
   args=[self.atom() for _ in range(4)];self.skip();return self.builder.r8(*args)
  self.take('rules');pars,guards,_,_=SPECS[name]
  args=[self.atom() for _ in pars]
  for _ in guards:self.skip()
  return self.builder.call(name,args)

raw=SRC.read_bytes();s=raw.decode();starts=list(re.finditer(r'^(?:private )?def (\w+)',s,re.M))
for j,m in enumerate(starts):
 name=m.group(1)
 if name=='s':break
 block=s[m.end():starts[j+1].start() if j+1<len(starts) else len(s)]
 before,body=block.split(':=',1);sig,target=before.split('Proof',1)
 pars=[]
 for g in re.findall(r'\(([^():]+)\s*:\s*A\)',sig):pars+=g.split()
 env={p:term('VAR',name,p) for p in pars};guards=[];ts=tokens(sig)
 for k,t in enumerate(ts):
  if t=='le':
   p=Parser(ts[k+1:],env);guards.append([p.atom(),p.atom()])
 SPECS[name]=(pars,guards,tokens(target),tokens(body.split('/--')[0].strip()))
 b=Builder(guards);p=Parser(SPECS[name][3],env,b);end=p.proof();assert p.i==len(p.ts)
 t=Parser(SPECS[name][2],env);out=t.form();assert t.i==len(t.ts)
 assert b.rows[end]['formula']==out,name
 CHECKED[name]={'name':name,'parameters':[env[p] for p in pars],'guards':guards,'output':out,'proof':b.rows,'endpoint':end}
 if name=='exchange':break

A=term('VAR','distribution','A');B=term('VAR','distribution','B');x=term('VAR','distribution','x')
b=Builder([]);qa=Q(x,A);qab=Q(x,I(A,B));qb=Q(x,B)
p=b.call('exchange',[qa,qab,qb]);q=b.emit('H6',[x,A,B],I(qa,I(qab,qb)));end=b.mp(p,q)
CHECKED['distribution']={'name':'distribution','parameters':[A,B,x],'guards':[],'output':I(qab,I(qa,qb)),'proof':b.rows,'endpoint':end}
cert={'format':'finite-native-proof-templates-v1','terms':TERMS,'templates':list(CHECKED.values()),'root':'distribution','meaning':'I=4*Cantor; Q(x,A)=4*Cantor(A,x)+2; VAR arbitrary natural parameter'}

# Replay has no Lean parser and does not trust K, S, exchange or order oracles.
def replay(cert):
 terms=cert['terms'];index={tuple(t):i for i,t in enumerate(terms)};done={}
 def im(a,b):return index[('I',a,b)]
 def qu(x,a):return index[('Q',x,a)]
 def substitute(t,m):
  if t in m:return m[t]
  f=terms[t]
  if f[0] in ('I','Q'):return index[(f[0],substitute(f[1],m),substitute(f[2],m))]
  return t
 def descend(t,p):
  for ch in p:
   assert ch in ('L','R') and terms[t][0]=='I'
   t=terms[t][1 if ch=='L' else 2]
  return t
 def check_order(u,a,w,guards):
  if w[0]=='path':assert len(w)==2 and descend(a,w[1])==u
  else:
   assert w[0]=='guard' and len(w)==4
   v,z=guards[w[1]]
   assert descend(v,w[2])==u and descend(a,w[3])==z
 for s in cert['templates']:
  assert s['name'] not in done;values=[]
  for j,r in enumerate(s['proof']):
   a=r['args'];k=r['rule']
   if k=='R8':
    aa,bb,cc,u,w=a;check_order(u,aa,w,s['guards'])
    out=im(im(im(cc,u),aa),im(im(aa,cc),im(bb,cc)))
   elif k=='H6':
    z,aa,bb=a;out=im(qu(z,aa),im(qu(z,im(aa,bb)),qu(z,bb)))
   elif k=='MP':
    major,minor=a;assert 0<=major<j and 0<=minor<j
    f=terms[values[major]];assert f[0]=='I' and f[1]==values[minor];out=f[2]
   elif k=='CALL':
    name,args,ws=a;old=done[name];assert len(args)==len(old['parameters'])
    mapping=dict(zip(old['parameters'],args));assert len(ws)==len(old['guards'])
    for (u,v),w in zip(old['guards'],ws):check_order(substitute(u,mapping),substitute(v,mapping),w,s['guards'])
    out=substitute(old['output'],mapping)
   else:raise AssertionError(k)
   assert out==r['formula'];values.append(out)
  assert values[s['endpoint']]==s['output'];done[s['name']]=s
 return done[cert['root']]['output']
assert replay(cert)==CHECKED['distribution']['output']
negative=0
bad=copy.deepcopy(cert);bad['templates'][-1]['proof'][-1]['args']=[1,0]
try:replay(bad)
except(AssertionError,KeyError,IndexError):negative+=1
bad=copy.deepcopy(cert)
for sc in bad['templates']:
 leaf=next((r for r in sc['proof'] if r['rule']=='R8'),None)
 if leaf:
  leaf['args'][-1]=['path','LLLLLLLLLLLL'];break
try:replay(bad)
except(AssertionError,KeyError,IndexError):negative+=1
assert negative==2
rawcert=(json.dumps(cert,separators=(',',':'))+'\n').encode()
(HERE/'native-distribution-template-certificate.json').write_bytes(rawcert)
counts={k:sum(r['rule']==k for sc in cert['templates'] for r in sc['proof']) for k in ('R8','MP','CALL','H6')}
out={'utc':datetime.now(timezone.utc).isoformat(),'status':'FINITE_NATIVE_PROOF_TEMPLATE_PASS','source_sha256':hashlib.sha256(raw).hexdigest(),'script_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'certificate_sha256':hashlib.sha256(rawcert).hexdigest(),'certificate_bytes':len(rawcert),'templates':len(cert['templates']),'term_nodes':len(TERMS),'rule_counts':counts,'negative_controls':negative,'endpoint':'Q_x(A->B) -> (Q_x A -> Q_x B)','scope':'Acyclic reusable finite AX/MP templates with explicit rho8 order conditions; CALL is certified macro expansion, not an added native rule.'}
(HERE/'native-distribution-template-result.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf-8');print(json.dumps(out))