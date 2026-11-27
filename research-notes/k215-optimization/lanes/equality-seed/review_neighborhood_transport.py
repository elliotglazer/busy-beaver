"""Read-only independent replay of root's neighborhood transport certificate.
Writes only this reviewer's owned lane. Does not import any proof generator.
"""
from pathlib import Path
from functools import lru_cache
import json,hashlib
H=Path(__file__).resolve().parent
T=H.parent/'integration'/'neighborhood-transport-certificate.json'
raw=T.read_bytes();cert=json.loads(raw)
assert hashlib.sha256(raw).hexdigest()=='c24bdd5f855a680ffc3f04f752e9885d028466e5810f890f117d412b87d1068d'
I=lambda p,q:('I',p,q)
Q=lambda v,p:('Q',v,p)
R=lambda a,b:('R',a,b)
E=lambda a,b:('E',a,b)
Z=('zero',);F=R(Z,Z)
N=lambda p:I(p,F)
Ex=lambda v,p:N(Q(v,N(p)))
And=lambda p,q:N(I(p,N(q)))
Iff=lambda p,q:And(I(p,q),I(q,p))
Ev=lambda v,a,b:And(Q(v,Iff(R(v,a),R(v,b))),Q(v,Iff(R(a,v),R(b,v))))
a,b,v=[('parameter',s)for s in ('a','b','v')]
expected={'E_to_Ev_generic':I(E(a,b),Ev(v,a,b)),
 'exists_Ev_generic':Ex(a,Ev(v,a,b)),
 'E_to_Ev_diagonal':I(E(a,a),Ev(v,a,a)),
 'exists_Ev_diagonal':Ex(a,Ev(v,a,a))}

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
  elif tag=='parameter':assert len(row)==2 and row[1]in('a','b','v');t=tuple(row)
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
  ass={(a,b),(v,a),(v,b)}if name.endswith('generic')else set()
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
wrong=dict(expected);wrong['exists_Ev_generic']=Ex(b,Ev(v,a,b))
try:replay(cert,wrong)
except AssertionError:pass
else:raise AssertionError('wrong witness binder accepted')
result={'status':'PASS_INDEPENDENT_READ_ONLY_REPLAY','certificate_sha256':hashlib.sha256(raw).hexdigest(),
 'nodes':len(cert['nodes']),**res,'G_or_equality_symmetry_axiom_present':False,
 'definition_match':'KEind222 wa,biff,Bin,Bout,Ev exact order',
 'side_conditions':'generic a!=b, v!=a,b; diagonal unrestricted',
 'PA_map':'I=4P; R=4P(container,member)+1; Q=4P(body,binder)+2; E=4P+3',
 'negative_control':'wrong existential witness binder rejected',
 'scope':'Research certificate replay, not Lean kernel proof; K/S/DNE and PA head/bundle adapters remain stated calibrated interfaces.'}
(H/'neighborhood-transport-independent-review.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result))
