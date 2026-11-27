"""Independent compact native proof-DAG replay. Never expands proof trees."""
from pathlib import Path
from functools import lru_cache
from collections import Counter
import json,hashlib,sys,copy,datetime
H=Path(__file__).resolve().parent;W=H.parents[2]
S=W/'lanes/equality-seed/full-q-n-calculus';L=W/'lanes/logical-basis/bb195-metatheory'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
CP='e89ed5a5aac76e4b6a8a65129070e6054a15b3c1bdb874be20105df8d5fa44a7'
BP='651d85d614c0a98e5a39c0b96d82d301ab79b9bc4ba72a7d277019a924082bb1'
SP='fbe5b7a86e142590cc8bbd919bcd32a3988c914e070933fd8b815e09da9a83c4'
certificate=S/'native-atom-slots-certificate.json';parent=L/'native-atom-alpha-certificate.json'
source=W/'lanes/q-machine/viable-alternative/q-full219/source.sites.json'
assert sha(certificate)==CP and sha(parent)==BP and sha(source)==SP
C=json.loads(certificate.read_text());B=json.loads(parent.read_text())
assert C['terms'][:len(B['terms'])]==B['terms']
assert C['templates'][:len(B['templates'])]==B['templates']
# Exact new source-axiom binding, including the two R transports and GATE.
sys.path.insert(0,str(W/'lanes/q-machine/full-first-order'));import as_baseline as b
src=b.s.tree(json.loads(source.read_text()))
I=lambda a,c:('I',a,c);R=lambda a,c:('R',a,c);E=lambda a,c:('E',a,c);Q=lambda a,c:('Q',a,c)
N=lambda a:I(a,'F');And=lambda a,c:N(I(a,N(c)));Ex=lambda x,a:N(Q(x,N(a)))
z,u=E('a','b'),R('a','b');X=R(z,u);Y=I(R('a',u),E(u,'b'))
theory=Ex(z,Q(u,And(I(Y,X),I(X,Y))))
gate=N(I(I(E('a','b'),Q('c',E('a','b'))),I(I(R('a','b'),Q('c',R('a','b'))),N(theory))))
expected_sources=[(503,786,I(Ex('b',Q('b','a')),'a')),
(786,1085,I(Q('b',Q('c','a')),Q('c',Q('b','a')))),
(1085,1381,I(R('a','b'),I(E('a','c'),R('c','b')))),
(1381,1677,I(E('a','b'),I(R('c','a'),R('c','b')))),
(1677,1908,Ex('b',E('a','b'))),
(1908,2258,I(Q('b','c'),I(Q('b',I('c','a')),Q('b','a')))),
(2258,2449,I(E('a','b'),E('b','a'))),(2449,4548,gate)]
for lo,hi,f in expected_sources:assert b.pa.parse(src,lo,hi)[0]==[(f,lo,hi)]

def replay(c):
 assert c['format']=='finite-native-atom-slots-v1'and c['parent_certificate_sha256']==BP and c['source_pin']==SP
 T=c['terms'];index={tuple(t):i for i,t in enumerate(T)};assert len(T)==len(index)
 free=[]
 for n,t in enumerate(T):
  if t[0]=='VAR':assert len(t)==3 and all(type(x)is str for x in t[1:]);free.append({n})
  elif t[0]=='NUM':assert len(t)==2 and type(t[1])is int and t[1]>=0;free.append(set())
  else:
   assert t[0]in('I','R','E','Q')and len(t)==3 and all(type(x)is int and 0<=x<n for x in t[1:])
   free.append(free[t[1]]|free[t[2]])
 make=lambda k,a,d:index[(k,a,d)];one=index[('NUM',1)]
 ni=lambda a:make('I',a,one);ex=lambda x,a:ni(make('Q',x,ni(a)))
 def encode(t,env):return(one if t=='F'else env[t])if isinstance(t,str)else make(t[0],encode(t[1],env),encode(t[2],env))
 def path(t,word):
  assert type(word)is str
  for q in word:assert q in'LR'and T[t][0]=='I';t=T[t][1 if q=='L'else 2]
  return t
 def bound(v,a,w,guards):
  if w[0]=='path':assert len(w)==2 and path(a,w[1])==v
  else:
   assert w[0]=='guard'and len(w)==4 and type(w[1])is int and 0<=w[1]<len(guards)
   lo,hi=guards[w[1]];assert path(lo,w[2])==v and path(a,w[3])==hi
 done={};counts=Counter()
 for s in c['templates']:
  name=s['name'];assert name not in done
  pars=s['parameters'];assert len(pars)==len(set(pars))and all(T[n][0]=='VAR'for n in pars)
  allowed=set(pars)
  def scope(n):assert type(n)is int and 0<=n<len(T)and free[n]<=allowed
  for a0,d0 in s['guards']+s.get('disequalities',[]):scope(a0);scope(d0)
  neq={frozenset(x)for x in s.get('disequalities',[])};assert all(len(x)==2 for x in neq)
  vals=[]
  for j,row in enumerate(s['proof']):
   rule=row['rule'];a=row['args'];scope(row['formula']);counts[rule]+=1
   if rule=='CALL':
    target,actual,witness=a;old=done[target];assert len(actual)==len(old['parameters'])and len(witness)==len(old['guards'])
    for x in actual:scope(x)
    subst=dict(zip(old['parameters'],actual))
    @lru_cache(None)
    def inst(n):
     if n in subst:return subst[n]
     t=T[n];return make(t[0],inst(t[1]),inst(t[2]))if t[0]in('I','R','E','Q')else n
    for (v,aa),ww in zip(old['guards'],witness):bound(inst(v),inst(aa),ww,s['guards'])
    for v,aa in old.get('disequalities',[]):assert inst(v)!=inst(aa)and frozenset((inst(v),inst(aa)))in neq
    got=inst(old['output'])
   elif rule=='MP':
    assert len(a)==2 and all(type(x)is int and 0<=x<j for x in a)
    major,minor=[vals[x]for x in a];assert T[major][0]=='I'and T[major][1]==minor;got=T[major][2]
   elif rule=='GEN':
    x,k=a;scope(x);assert type(k)is int and 0<=k<j;got=make('Q',x,vals[k])
   else:
    assert rule in('R8','H1','H2','H3','H4','H5','H6','SYM','GATE')
    for x in(a[:4]if rule=='R8'else a):scope(x)
    II=lambda x,y:make('I',x,y);RR=lambda x,y:make('R',x,y);EE=lambda x,y:make('E',x,y);QQ=lambda x,y:make('Q',x,y)
    if rule=='R8':
     aa,bb,cc,uu,ww=a;bound(uu,aa,ww,s['guards']);got=II(II(II(cc,uu),aa),II(II(aa,cc),II(bb,cc)))
    elif rule=='H1':x,aa=a;got=II(ex(x,QQ(x,aa)),aa)
    elif rule=='H2':x,y,aa=a;got=II(QQ(x,QQ(y,aa)),QQ(y,QQ(x,aa)))
    elif rule=='H3':x,d,y=a;got=II(RR(x,d),II(EE(x,y),RR(y,d)))
    elif rule=='H4':x,y,d=a;got=II(EE(x,y),II(RR(d,x),RR(d,y)))
    elif rule=='H5':x,y=a;got=ex(x,EE(y,x))
    elif rule=='H6':x,aa,bb=a;got=II(QQ(x,aa),II(QQ(x,II(aa,bb)),QQ(x,bb)))
    elif rule=='SYM':x,y=a;got=II(EE(x,y),EE(y,x))
    else:
     x,y,q=a;assert x!=q and y!=q and frozenset((x,q))in neq and frozenset((y,q))in neq
     got=encode(gate,{'a':x,'b':y,'c':q})
   assert got==row['formula'],(name,j,rule)
   vals.append(got)
  k=s['endpoint'];assert type(k)is int and 0<=k<len(vals)and vals[k]==s['output'];done[name]=s
 roots=['firstAtomAlphaForward','firstAtomAlphaReverse','diagonalAtomAlphaForward','diagonalAtomAlphaReverse','firstAtomSameBinder','diagonalAtomSameBinder']
 assert c['roots']==roots
 for name in roots:
  s=done[name];assert s['guards']==[]
  if name.startswith('first'):
   if name.endswith('SameBinder'):a,x=s['parameters'];left=right=make('Q',x,make('R',x,a));ne=[]
   else:
    a,x,y=s['parameters'];left=make('Q',x,make('R',x,a));right=make('Q',y,make('R',y,a));ne=[(a,x),(a,y),(x,y)]
  else:
   if name.endswith('SameBinder'):x,=s['parameters'];left=right=make('Q',x,make('R',x,x));ne=[]
   else:
    x,y=s['parameters'];left=make('Q',x,make('R',x,x));right=make('Q',y,make('R',y,y));ne=[(x,y)]
  if name.endswith('Reverse'):left,right=right,left
  assert s['output']==make('I',left,right)
  assert {frozenset(p)for p in s.get('disequalities',[])}=={frozenset(p)for p in ne}
 return dict(counts)
counts=replay(C)
negative=[]
for mode in ['wrong_H3_order','wrong_H4_order','open_GEN','missing_diagonal_freshness']:
 c=copy.deepcopy(C)
 if mode.startswith('wrong'):
  rule='H3'if'H3'in mode else'H4'
  row=next(r for s in c['templates'][60:]for r in s['proof']if r['rule']==rule);row['args'][0],row['args'][1]=row['args'][1],row['args'][0]
 elif mode=='open_GEN':
  s=c['templates'][60];r=next(r for r in s['proof']if r['rule']=='GEN');r['args'][1]=len(s['proof'])
 else:next(s for s in c['templates']if s['name']=='diagonalAtomAlphaForward')['disequalities']=[]
 try:replay(c)
 except(AssertionError,KeyError,ValueError,IndexError):negative.append(mode)
 else:raise AssertionError(('mutation accepted',mode))
# Disjoint exhaustive equality-pattern partition, tested without proof unfolding.
branches=Counter()
def binding(v,b):return('bound',)if v==b else('free',v)
for a in range(6):
 for x in range(6):
  for y in range(6):
   initial=tuple(binding(i,x)for i in(x,a))
   if x==y:kind='same';target=(x,a)
   elif a==x:kind='diagonal';target=(y,y)
   elif a==y:kind='capture';target=(y,a)
   else:kind='first';target=(y,a)
   equal=initial==tuple(binding(i,y)for i in target)
   assert equal==(kind!='capture');branches[kind]+=1
r={'utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'status':'INDEPENDENT_COMPACT_NATIVE_ATOM_SLOTS_PASS',
   'certificate_sha256':CP,'parent_sha256':BP,'source_sha256':SP,'certificate_bytes':certificate.stat().st_size,
   'shared_terms':len(C['terms']),'templates_replayed':len(C['templates']),'rule_counts':counts,
   'actual_source_formulas_parsed':len(expected_sources),'negative_controls':negative,'capture_partition':dict(branches),
   'roots':C['roots'],'checker_sha256':sha(Path(__file__)),
   'scope':'Independent symbolic proof DAG, exact source-head/GATE and capture review; no expanded proof tree, kernel, weak-base or literal TM claim.'}
if '--write'in sys.argv:(H/'native-atom-slots-independent-audit.json').write_text(json.dumps(r,indent=2)+'\n')
print(json.dumps(r))
