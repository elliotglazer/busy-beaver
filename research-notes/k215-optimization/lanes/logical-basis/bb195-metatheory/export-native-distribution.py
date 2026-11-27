"""Export a finite rho8/MP/head6 proof from the pinned implication recipes.
The certificate checker below uses only literal native axioms and explicit
constructor-order paths, not K/S/exchange as trusted rules.
"""
from pathlib import Path
import re,json,hashlib
from functools import lru_cache
from datetime import datetime,timezone
HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[2]
SRC=ROOT/'lanes/bb196-lean-build/pa196/M6/Logic/RestrictedImplication.lean'
TERMS=[];TM={};ROWS=[];RM={};SPECS={};USED=set()
def term(kind,*args):
 key=(kind,*args)
 if key not in TM:
  assert len(TERMS)<30000
  TM[key]=len(TERMS);TERMS.append(list(key))
 return TM[key]
def I(a,b):return term('I',a,b)
def Q(x,a):return term('Q',x,a)
def rho(a,b,c,u):return I(I(I(c,u),a),I(I(a,c),I(b,c)))
def emit(row,formula):
 key=tuple(row)
 if key not in RM:
  assert len(ROWS)<15000
  RM[key]=len(ROWS);ROWS.append({'rule':row[0],'args':row[1:],'formula':formula})
 return RM[key]
def mp(major,minor):
 form=TERMS[ROWS[major]['formula']]
 assert form[0]=='I' and form[1]==ROWS[minor]['formula'],(major,minor,form)
 return emit(['MP',major,minor],form[2])
@lru_cache(None)
def path(small,big):
 if small==big:return ''
 f=TERMS[big]
 if f[0]=='I':
  p=path(small,f[1])
  if p is not None:return 'L'+p
  p=path(small,f[2])
  if p is not None:return 'R'+p
 return None
def row(a,b,c,u):
 p=path(u,a)
 assert p is not None,('unproved dominance',a,b,c,u)
 return emit(['R8',a,b,c,u,p],rho(a,b,c,u))

def tokens(s):return re.findall(r'[A-Za-z_][A-Za-z0-9_.]*|\u27f9|[()]',s)
class Parser:
 def __init__(self,ts,env):self.ts=ts;self.i=0;self.env=env
 def take(self,t=None):
  s=self.ts[self.i];self.i+=1
  if t is not None:assert s==t,(s,t,self.ts[self.i-4:self.i+4])
  return s
 def atom(self):
  if self.ts[self.i]=='(':
   self.take('(');a=self.form();self.take(')');return a
  return self.env[self.take()]
 def form(self):
  a=self.atom()
  if self.i<len(self.ts) and self.ts[self.i]=='\u27f9':
   self.take();return I(a,self.form())
  return a
 def skip(self):
  if self.take()=='(':
   depth=1
   while depth:
    t=self.take();depth+=(t=='(')-(t==')')
 def proof(self):
  if self.ts[self.i]=='(':
   self.take('(');v=self.proof();self.take(')');return v
  name=self.take()
  if name=='rules.mp':return mp(self.proof(),self.proof())
  if name=='rules.row':
   args=[self.atom() for _ in range(4)];self.skip();return row(*args)
  assert name in SPECS,name
  self.take('rules')
  pars,guards,_,_=SPECS[name]
  args=[self.atom() for _ in pars]
  for _ in range(guards):self.skip()
  return call(name,tuple(args))

raw=SRC.read_bytes();text=raw.decode('utf-8')
starts=list(re.finditer(r'^(?:private )?def (\w+)',text,re.M))
for j,m in enumerate(starts):
 name=m.group(1)
 if name=='s':break
 block=text[m.end(): starts[j+1].start() if j+1<len(starts) else len(text)]
 before,body=block.split(':=',1)
 pars=[]
 for g in re.findall(r'\(([^():]+)\s*:\s*A\)',before):pars+=g.split()
 guards=len(re.findall(r'\(h\d+\s*:',before))
 target=before[before.index('Proof')+5:]
 body=body.split('/--')[0].strip()
 SPECS[name]=(pars,guards,tokens(target),tokens(body))

@lru_cache(None)
def call(name,args):
 USED.add(name)
 pars,guards,target,body=SPECS[name]
 assert len(args)==len(pars)
 env=dict(zip(pars,args))
 p=Parser(body,env);result=p.proof();assert p.i==len(body),(name,body[p.i:])
 t=Parser(target,env);wanted=t.form();assert t.i==len(target)
 assert ROWS[result]['formula']==wanted,name
 return result

A=term('PARAM','A');B=term('PARAM','B');x=term('PARAM','x')
qa=Q(x,A);qab=Q(x,I(A,B));qb=Q(x,B)
ex=call('exchange',(qa,qab,qb))
h6=emit(['H6',x,A,B],I(qa,I(qab,qb)))
end=mp(ex,h6)
assert ROWS[end]['formula']==I(qab,I(qa,qb))

# Replay without consulting any source helper or exported theorem names.
def replay(terms,rows):
 vals=[]
 index={tuple(t):i for i,t in enumerate(terms)}
 def im(a,b):return index[('I',a,b)]
 def qu(z,a):return index[('Q',z,a)]
 for i,r in enumerate(rows):
  a=r['args'];k=r['rule']
  if k=='R8':
   aa,bb,cc,u,p=a;v=aa
   for ch in p:
    f=terms[v];assert f[0]=='I';v=f[1 if ch=='L' else 2]
   assert v==u
   v=im(im(im(cc,u),aa),im(im(aa,cc),im(bb,cc)))
  elif k=='H6':
   z,aa,bb=a;v=im(qu(z,aa),im(qu(z,im(aa,bb)),qu(z,bb)))
  elif k=='MP':
   major,minor=a;assert 0<=major<i and 0<=minor<i
   f=terms[vals[major]];assert f[0]=='I' and f[1]==vals[minor];v=f[2]
  else:raise AssertionError(k)
  assert v==r['formula'];vals.append(v)
 return vals[-1]
assert replay(TERMS,ROWS)==ROWS[end]['formula']
# Complete output is a closed proof schema over natural number parameters.
cert={'codec':{'I':'4*Cantor(a,b)','Q':'4*Cantor(body,binder)+2'},'parameters':['A','B','x'],'terms':TERMS,'proof':ROWS,'endpoint':end,'endpoint_formula':ROWS[end]['formula']}
rawcert=(json.dumps(cert,separators=(',',':'))+'\n').encode()
(HERE/'native-distribution-certificate.json').write_bytes(rawcert)
# Negative controls perturb an MP and a dominance path.
import copy
neg=0
bad=copy.deepcopy(ROWS);bad[-1]['args']=[h6,ex]
try:replay(TERMS,bad)
except(AssertionError,KeyError):neg+=1
bad=copy.deepcopy(ROWS)
idx=next(i for i,r in enumerate(bad) if r['rule']=='R8' and r['args'][-1])
bad[idx]['args'][-1]+='L'
try:replay(TERMS,bad)
except(AssertionError,KeyError):neg+=1
assert neg==2
out={'utc':datetime.now(timezone.utc).isoformat(),'status':'EXPLICIT_NATIVE_DISTRIBUTION_CERTIFICATE_PASS','source_sha256':hashlib.sha256(raw).hexdigest(),'script_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'certificate_sha256':hashlib.sha256(rawcert).hexdigest(),'certificate_bytes':len(rawcert),'term_nodes':len(TERMS),'proof_rows':len(ROWS),'rule_counts':{k:sum(r['rule']==k for r in ROWS) for k in ('R8','MP','H6')},'used_source_templates':sorted(USED),'negative_controls':neg,'endpoint':'Q_x(A->B) -> (Q_x A -> Q_x B)','scope':'Uniform finite AX/MP proof with explicit structural dominance witnesses; not a kernel or literal command certificate.'}
(HERE/'native-distribution-result.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf-8')
print(json.dumps(out))