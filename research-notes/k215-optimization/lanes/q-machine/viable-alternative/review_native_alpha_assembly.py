"""Independent exact-prefix reader for the three native alpha assembly roots."""
from pathlib import Path
from collections import Counter
from functools import lru_cache
import copy, hashlib, json
ROOT=Path(__file__).resolve().parents[3]
LANE=ROOT/'lanes/k-schema/viable-alternative'
BASEPIN='fa7a109b1575b77937553d2f3a84a6f1dcf6ead49aa3792b1da075d6afe04468'
PIN='4b782d298be1a0f7c31545a155bb08e2341a0582b693fe04b959c20ed4d20c30'
braw=(LANE/'native-exists-elim-certificate.json').read_bytes()
raw=(LANE/'native-alpha-assembly-certificate.json').read_bytes()
assert hashlib.sha256(braw).hexdigest()==BASEPIN
assert hashlib.sha256(raw).hexdigest()==PIN
BASE=json.loads(braw); CERT=json.loads(raw)
NAMES=['nativeSpecializationQuantifiedInputs','quantifierVacuityQuantifiedInput','nativeAlphaLiftQuantifiedInputs']

def check(c):
 assert c['parent_certificate_sha256']==BASEPIN
 assert c['source_pin']==BASE['source_pin'] and c['meaning']==BASE['meaning']
 assert c['templates'][:len(BASE['templates'])]==BASE['templates']
 assert c['terms'][:len(BASE['terms'])]==BASE['terms']
 assert len(c['templates'])==len(BASE['templates'])+3 and c['roots']==NAMES
 ts=c['terms']; ix={tuple(t):i for i,t in enumerate(ts)}; assert len(ix)==len(ts)
 fv=[]
 for i,t in enumerate(ts):
  if t[0]=='VAR':assert len(t)==3;fv.append({i})
  elif t[0]=='NUM':assert len(t)==2 and type(t[1]) is int and t[1]>=0;fv.append(set())
  else:
   assert t[0] in ('I','Q','R','E') and len(t)==3
   assert all(type(j) is int and 0<=j<i for j in t[1:])
   fv.append(fv[t[1]]|fv[t[2]])
 def con(k,a,b):return ix[(k,a,b)]
 def I(a,b):return con('I',a,b)
 def Q(x,a):return con('Q',x,a)
 def E(x,y):return con('E',x,y)
 F=ix[('NUM',1)]
 def N(a):return I(a,F)
 def EX(x,a):return N(Q(x,N(a)))
 def scoped(i,scope):assert type(i) is int and 0<=i<len(ts) and fv[i]<=scope
 @lru_cache(None)
 def subst(t,pairs):
  env=dict(pairs)
  if t in env:return env[t]
  a=ts[t]
  return con(a[0],subst(a[1],pairs),subst(a[2],pairs)) if a[0] in ('I','Q','R','E') else t
 def path(t,word):
  for s in word:
   assert s in ('L','R') and ts[t][0]=='I'
   t=ts[t][1 if s=='L' else 2]
  return t
 def dominance(u,a,w,guards):
  assert isinstance(w,list) and w
  if w[0]=='path':assert len(w)==2 and path(a,w[1])==u
  else:
   assert w[0]=='guard' and len(w)==4 and type(w[1]) is int and 0<=w[1]<len(guards)
   lo,hi=guards[w[1]];assert path(lo,w[2])==u and path(a,w[3])==hi
 def distinct(a,b,guards):return a!=b and any({a,b}=={x,y} for x,y in guards)
 known={s['name']:s for s in BASE['templates']}; counts=Counter(); rowsizes={}
 for num,s in enumerate(c['templates'][len(BASE['templates']):]):
  assert s['name']==NAMES[num] and s['name'] not in known
  ps=s['parameters']; assert len(ps)==len(set(ps))
  assert [ts[i][2] for i in ps]==(['x','y','a'] if num==1 else ['x','y','a','b'])
  assert all(ts[i][0]=='VAR' for i in ps)
  scope=set(ps); assert s['guards']==[] and s.get('disequalities',[])==[]
  scoped(s['output'],scope); vals=[]
  for j,row in enumerate(s['proof']):
   op=row['rule']; a=row['args']; scoped(row['formula'],scope);counts[op]+=1
   assert op in ('CALL','MP','H2','H5','H6') # This exact extension has no GEN or assumptions.
   if op=='CALL':
    assert len(a)==3;name,args,ws=a;assert name in known
    old=known[name];assert len(args)==len(old['parameters']) and len(ws)==len(old['guards'])
    for t in args:scoped(t,scope)
    env=tuple(zip(old['parameters'],args))
    for (u,v),w in zip(old['guards'],ws):dominance(subst(u,env),subst(v,env),w,s['guards'])
    for u,v in old.get('disequalities',[]):assert distinct(subst(u,env),subst(v,env),s['disequalities'])
    out=subst(old['output'],env)
   elif op=='MP':
    assert len(a)==2 and all(type(p) is int and 0<=p<j for p in a)
    major,minor=a;z=ts[vals[major]];assert z[0]=='I' and z[1]==vals[minor];out=z[2]
   else:
    for t in a:scoped(t,scope)
    if op=='H2':
     assert len(a)==3;x,y,A=a;out=I(Q(x,Q(y,A)),Q(y,Q(x,A)))
    elif op=='H5':
     assert len(a)==2;x,y=a;out=EX(x,E(y,x))
    else:
     assert len(a)==3;x,A,B=a;out=I(Q(x,A),I(Q(x,I(A,B)),Q(x,B)))
   assert out==row['formula'];vals.append(out)
  e=s['endpoint'];assert type(e) is int and 0<=e<len(vals) and vals[e]==s['output']
  if num==0:
   x,y,A,B=ps;expected=I(Q(x,I(A,I(E(y,x),B))),I(Q(x,I(B,Q(x,B))),I(Q(x,A),B)))
  elif num==1:
   x,y,A=ps;expected=I(Q(x,I(A,Q(y,A))),I(Q(x,A),Q(y,Q(x,A))))
  else:
   x,y,A,B=ps;expected=I(Q(x,I(A,Q(y,A))),I(Q(y,I(Q(x,A),B)),I(Q(x,A),Q(y,B))))
  assert s['output']==expected
  known[s['name']]=s;rowsizes[s['name']]=len(vals)
 return {'new_rule_counts':dict(counts),'new_rows':rowsizes,'terms':len(ts),'templates':len(c['templates'])}

def mutated(mode):
 c=copy.deepcopy(CERT);s=c['templates'][-3]
 if mode=='reverse_mp':
  r=next(r for r in s['proof'] if r['rule']=='MP');r['args'].reverse()
 elif mode=='future_mp':
  j,r=next((j,r) for j,r in enumerate(s['proof']) if r['rule']=='MP');r['args'][0]=j
 elif mode=='wrong_h5_orientation':
  r=next(r for r in s['proof'] if r['rule']=='H5');r['args'].reverse()
 elif mode=='wrong_h6_conclusion':
  r=next(r for r in s['proof'] if r['rule']=='H6');r['formula']=s['output']
 elif mode=='wrong_call_output':s['proof'][0]['formula']=s['output']
 elif mode=='forward_call':
  r=next(r for r in s['proof'] if r['rule']=='CALL');r['args'][0]=NAMES[-1]
 elif mode=='foreign_call_argument':
  r=next(r for r in s['proof'] if r['rule']=='CALL');r['args'][1][0]=BASE['templates'][0]['parameters'][0]
 elif mode=='open_gen':s['proof'][0]['rule']='GEN';s['proof'][0]['args']=[s['parameters'][0],0]
 elif mode=='unregistered_substitution':s['proof'][0]['rule']='SUBST'
 elif mode=='drop_quantified_premise':
  t=c['terms'][s['output']];s['output']=t[2]
 elif mode=='tamper_parent_guard':c['templates'][1]['guards']=[]
 else:raise AssertionError(mode)
 return c

if __name__=='__main__':
 result=check(CERT);neg=[]
 for mode in ('reverse_mp','future_mp','wrong_h5_orientation','wrong_h6_conclusion','wrong_call_output','forward_call','foreign_call_argument','open_gen','unregistered_substitution','drop_quantified_premise','tamper_parent_guard'):
  try:check(mutated(mode))
  except (AssertionError,KeyError,IndexError,TypeError):neg.append(mode)
  else:raise AssertionError(('MUTATION ACCEPTED',mode))
 result.update(status='NATIVE_ALPHA_ASSEMBLY_EXTENSION_PASS',certificate_sha256=PIN,parent_certificate_sha256=BASEPIN,checker_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),negative_controls=neg,scope='Exact accepted-prefix extension replay. Three closed theorem schemas with explicit quantified premises; no new GEN, HYP, SUBST, source change, full recursion, or kernel claim.')
 print(json.dumps(result,indent=2))
