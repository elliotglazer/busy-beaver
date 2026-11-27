"""Independent read-only replay of the frozen specialization/alpha certificate.
Uses this reviewer's independent schema reconstruction, not root's verifier.
"""
from pathlib import Path
from functools import lru_cache
import json,hashlib,gzip
H=Path(__file__).resolve().parent
T=H.parent/'integration'/'neighborhood-specialization-certificate.json.gz'
packed=T.read_bytes()
assert hashlib.sha256(packed).hexdigest()=='6511f0f67eedf97beea9ab78eb65723a2afd36ce2adbeaa00152f94e35c5c685'
raw=gzip.decompress(packed)
assert hashlib.sha256(raw).hexdigest()=='42279fe1c26fefd353b6edc82f7df0aacdb15076fcc3e46e90401ee886c77153'
cert=json.loads(raw)
I=lambda p,q:('I',p,q)
Q=lambda v,p:('Q',v,p)
R=lambda a,b:('R',a,b)
E=lambda a,b:('E',a,b)
Z=('zero',);F=R(Z,Z)
N=lambda p:I(p,F)
Ex=lambda v,p:N(Q(v,N(p)))
And=lambda p,q:N(I(p,N(q)))
Iff=lambda p,q:And(I(p,q),I(q,p))
a,b,v,d,w=[('parameter',s)for s in ('a','b','v','d','w')]
expected={};conditions={}
for label in ('Bin','Bout'):
 bi=lambda probe,x,y:Iff(R(probe,x),R(probe,y))if label=='Bin'else Iff(R(x,probe),R(y,probe))
 for suffix,dest,aa,bb,ass in[
  ('generic',d,a,b,[(a,b),(v,d),(v,a),(v,b),(d,a),(d,b)]),
  ('d_eq_a',a,a,b,[(a,b),(v,a),(v,b)]),
  ('d_eq_b',b,a,b,[(a,b),(v,a),(v,b)]),
  ('a_eq_b',d,a,a,[])]:
  name=label+'_spec_'+suffix
  expected[name]=I(Q(v,bi(v,aa,bb)),bi(dest,aa,bb));conditions[name]=set(ass)
 for suffix,to,aa,bb,ass in[
  ('same_probe',v,a,b,[]),
  ('generic',w,a,b,[(a,b),(v,w),(v,a),(v,b),(w,a),(w,b)]),
  ('a_eq_b',w,a,a,[(v,w),(v,a),(w,a)])]:
  name=label+'_alpha_'+suffix
  expected[name]=I(Q(v,bi(v,aa,bb)),Q(to,bi(to,aa,bb)));conditions[name]=set(ass)

def schema(rule,args):
 if rule=='K':x,y=args;return I(x,I(y,x))
 if rule=='S':x,y,z=args;return I(I(x,I(y,z)),I(I(x,y),I(x,z)))
 if rule=='DNE':x,=args;return I(N(N(x)),x)
 if rule=='rho1':i,j=args;return Ex(i,E(i,j))
 if rule=='rho2':i,x,y=args;return I(Q(i,I(x,y)),I(Q(i,x),Q(i,y)))
 if rule=='rho3':x,y,d=args;return I(E(x,y),I(R(d,x),R(d,y)))
 if rule=='rho4':i,j,x=args;return I(Q(i,Q(j,x)),Q(j,Q(i,x)))
 if rule=='rho5':x,y,d=args;return I(E(d,x),I(R(d,y),R(x,y)))
 if rule=='rho6':i,x=args;return I(Ex(i,Q(i,x)),x)
 assert rule=='SafeSeed',rule
 x,y,m=args
 req=Q(y,I(Q(y,I(R(y,m),m)),m))
 sub=Q(m,I(R(m,x),R(m,y)))
 rr=Q(x,I(sub,req))
 clos=Q(y,I(R(y,m),N(Q(x,I(rr,m)))))
 core=Q(m,I(clos,N(req)))
 return N(I(I(E(x,y),Q(m,E(x,y))),I(I(R(x,y),Q(m,R(x,y))),core)))

def replay(c,goals):
 ts=[]
 for k,row in enumerate(c['terms']):
  tag=row[0]
  if tag=='zero':assert len(row)==1;t=Z
  elif tag=='parameter':assert len(row)==2 and row[1]in('a','b','v','d','w');t=tuple(row)
  else:
   assert tag in('I','Q','R','E','succ')
   assert len(row)==(2 if tag=='succ'else 3)
   assert all(isinstance(i,int)and 0<=i<k for i in row[1:])
   t=(tag,*[ts[i]for i in row[1:]])
  ts.append(t)
 done=[];resource=set();gen_count=0
 for k,(rule,f,parents,args)in enumerate(c['nodes']):
  assert 0<=f<len(ts) and all(0<=i<len(ts)for i in args)
  assert all(isinstance(i,int)and 0<=i<k for i in parents)
  f=ts[f];args=[ts[i]for i in args]
  if rule=='mp':
   assert len(parents)==2 and not args
   assert done[parents[0]]==I(done[parents[1]],f)
  elif rule=='gen':
   assert len(parents)==len(args)==1
   assert f==Q(args[0],done[parents[0]])
   gen_count+=1
  else:
   assert not parents and f==schema(rule,args)
  resource.add(rule);done.append(f)
 # The format admits no hypothesis/discharge node. Inductively every node is
 # a theorem, so every GEN here is applied to a theorem without assumptions.
 assert set(c['outputs'])==set(goals)==set(c['goals'])
 @lru_cache(None)
 def pos(t):
  return t[0]in('R','Q','E','succ')or t[0]=='I'and any(pos(z)for z in t[1:])
 @lru_cache(None)
 def domination_path(t,s):
  if t==s:return ()
  if t[0]not in('I','Q','R','E','succ'):return None
  strict=t[0]!='I'or any(pos(z)for z in t[1:])
  for z in t[1:]:
   tail=domination_path(z,s)
   if tail is not None:return (strict,)+tail
  return None
 def ne(x,y,assumptions):
  if(x,y)in assumptions or(y,x)in assumptions:return True
  for p,q in((x,y),(y,x)):
   path=domination_path(p,q)
   if path is not None and any(path):return True
  return False
 guards={};unique_safe=set()
 for name,j in c['outputs'].items():
  assert 0<=j<len(done)
  assert done[j]==goals[name]==ts[c['goals'][name]]
  ass=conditions[name]
  assert {(ts[x],ts[y])for x,y in c['conditions'][name]}==ass
  todo=[j];seen=set();count=0
  while todo:
   k=todo.pop()
   if k in seen:continue
   seen.add(k);rule,_,parents,args=c['nodes'][k];todo.extend(parents)
   if rule=='SafeSeed':
    x,y,m=[ts[i]for i in args]
    assert ne(m,x,ass)and ne(m,y,ass)
    count+=2;unique_safe.add(k)
  guards[name]=count
 assert not ne(a,a,set())
 return {'resources':sorted(resource),'gen_nodes':gen_count,'guards':guards,'unique_safe_nodes':len(unique_safe)}

res=replay(cert,expected)
wrong=dict(expected);wrong['Bin_spec_d_eq_a']=N(expected['Bin_spec_d_eq_a'])
try:replay(cert,wrong)
except AssertionError:pass
else:raise AssertionError('changed specialization goal accepted')
# Check the arithmetic guard itself, not just the serialized condition identity.
original=conditions['Bin_spec_generic'];conditions['Bin_spec_generic']=original-{(v,d)}
mut=json.loads(raw)
terms=mut['terms'];ids={tuple(t):i for i,t in enumerate(terms)if t[0]=='parameter'}
vi=ids[('parameter','v')];di=ids[('parameter','d')]
mut['conditions']['Bin_spec_generic']=[xy for xy in mut['conditions']['Bin_spec_generic']if xy!=[vi,di]]
try:replay(mut,expected)
except AssertionError:pass
else:raise AssertionError('missing freshness accepted by guard checker')
conditions['Bin_spec_generic']=original
result={'status':'PASS_INDEPENDENT_READ_ONLY_REPLAY','stored_sha256':hashlib.sha256(packed).hexdigest(),
 'raw_sha256':hashlib.sha256(raw).hexdigest(),'nodes':len(cert['nodes']),'outputs':list(expected),**res,
 'negative_controls':['altered specialization endpoint rejected','freshness removed from both manifest and reviewer assumptions rejected'],
 'case_scope':'Specialization v distinct from d,a,b; a=b diagonal unrestricted. Alpha both probes fresh from a,b, with same-probe identity explicit.',
 'scope':'Exact finite research-certificate replay only, not Lean/Rocq theorem or completed K interpretation.'}
(H/'neighborhood-specialization-independent-review.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result))
