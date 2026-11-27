"""Small checked classical FOL proof of the generalized safe-negative seed lemma.
B(x,y) is arbitrary matrix truth, M(y,c) membership, S(x,y) subset.
No equality, choice, alpha-renaming rule, set axiom, or numeric-code evaluation.
"""
from pathlib import Path
from functools import lru_cache
import json,hashlib
H=Path(__file__).resolve().parent
F=('false',)
I=lambda a,b:('imp',a,b)
N=lambda a:I(a,F)
And=lambda a,b:('and',a,b)
All=lambda x,p:('all',x,p)
Ex=lambda x,p:('ex',x,p)
B=lambda x,y:('atom','B',x,y)
M=lambda x,y:('atom','M',x,y)
S=lambda x,y:('atom','S',x,y)
serial=0
def fresh():
 global serial
 serial+=1;return 'v'+str(serial)
def fv(p):
 if p[0]=='false':return set()
 if p[0]=='atom':return set(p[2:])
 if p[0] in ['all','ex']:return fv(p[2])-{p[1]}
 return fv(p[1])|fv(p[2])
def sub(p,x,t):
 if p[0]=='false':return p
 if p[0]=='atom':return (*p[:2],*[t if a==x else a for a in p[2:]])
 if p[0] in ['all','ex']:
  if p[1]==x:return p
  assert p[1]!=t or x not in fv(p),'capture'
  return (p[0],p[1],sub(p[2],x,t))
 return (p[0],sub(p[1],x,t),sub(p[2],x,t))
def normal(p,ctx=()):
 if p[0]=='false':return p
 if p[0]=='atom':return (*p[:2],*[('bound',ctx[::-1].index(x)) if x in ctx else ('free',x) for x in p[2:]])
 if p[0] in ['all','ex']:return p[0],normal(p[2],ctx+(p[1],))
 return p[0],normal(p[1],ctx),normal(p[2],ctx)
def eq(a,b):return normal(a)==normal(b)
ns=[]
def put(rule,p,parents=(),args=(),opened=frozenset()):
 i=len(ns);ns.append(dict(rule=rule,p=p,parents=parents,args=args,opened=opened));return i
def form(i):return ns[i]['p']
def hyp(p):
 i=len(ns);return put('hyp',p,args=(i,),opened=frozenset([i]))
def mp(a,b):
 p=form(a);assert p[0]=='imp' and eq(p[1],form(b))
 return put('mp',p[2],(a,b),opened=ns[a]['opened']|ns[b]['opened'])
def ii(h,p):return put('impI',I(form(h),form(p)),(p,),args=(h,),opened=ns[p]['opened']-{h})
def efq(p,q):
 assert form(p)==F;return put('falseE',q,(p,),opened=ns[p]['opened'])
def dne(p):
 f=form(p);assert f[0]=='imp' and f[2]==F and f[1][0]=='imp' and f[1][2]==F
 return put('DNE',f[1][1],(p,),opened=ns[p]['opened'])
def ai(a,b):return put('andI',And(form(a),form(b)),(a,b),opened=ns[a]['opened']|ns[b]['opened'])
def ae(p,side):
 assert form(p)[0]=='and';return put('andE',form(p)[side+1],(p,),args=(side,),opened=ns[p]['opened'])
def ui(x,p):
 assert all(x not in fv(form(i)) for i in ns[p]['opened'])
 return put('allI',All(x,form(p)),(p,),args=(x,),opened=ns[p]['opened'])
def ue(p,t):
 f=form(p);assert f[0]=='all';return put('allE',sub(f[2],f[1],t),(p,),args=(t,),opened=ns[p]['opened'])
def ei(goal,t,p):
 assert goal[0]=='ex' and eq(sub(goal[2],goal[1],t),form(p))
 return put('exI',goal,(p,),args=(t,),opened=ns[p]['opened'])
def ee(p,x,h,q):
 f=form(p);assert f[0]=='ex' and eq(form(h),sub(f[2],f[1],x))
 opened=ns[p]['opened']|(ns[q]['opened']-{h})
 assert x not in fv(f)|fv(form(q))
 assert all(x not in fv(form(i)) for i in opened)
 return put('exE',form(q),(p,q),args=(x,h),opened=opened)
def negleft(p):
 # not(A -> D) proves A, classically.
 a,d=form(p)[1][1:];na=hyp(N(a));ha=hyp(a)
 return dne(ii(na,mp(p,ii(ha,efq(mp(na,ha),d)))))
def negright(p):
 a,d=form(p)[1][1:];hd=hyp(d);ha=hyp(a)
 return ii(hd,mp(p,ii(ha,hd)))
def notall(p):
 f=form(p)[1];assert form(p)[2]==F and f[0]=='all'
 x,body=f[1:];goal=Ex(x,N(body));ng=hyp(N(goal));nb=hyp(N(body))
 px=dne(ii(nb,mp(ng,ei(goal,x,nb))))
 return dne(ii(ng,mp(p,ui(x,px))))

@lru_cache(None)
def reqs(x,c):
 y,z=fresh(),fresh()
 return All(y,I(All(z,I(M(z,c),B(x,z))),B(x,y)))
@lru_cache(None)
def reqp(x,c):
 y,z=fresh(),fresh()
 return All(y,I(N(B(x,y)),Ex(z,And(N(B(x,z)),M(z,c)))))
@lru_cache(None)
def ds(y,c):
 u=fresh();return All(u,I(S(u,y),reqs(u,c)))
@lru_cache(None)
def dp(y,c):
 u=fresh();return All(u,I(S(u,y),reqp(u,c)))
@lru_cache(None)
def cls(c):
 y,x=fresh(),fresh();return All(y,I(M(y,c),N(All(x,I(ds(y,c),B(x,y))))))
@lru_cache(None)
def clp(c):
 y,x=fresh(),fresh();return All(y,I(M(y,c),Ex(x,And(N(B(x,y)),dp(y,c)))))
@lru_cache(None)
def req_forward(x,c):
 hs=hyp(reqs(x,c));goal=reqp(x,c);y=goal[1];body=goal[2]
 hn=hyp(body[1]);ex=body[2];ne=hyp(N(ex));z=fresh();hm=hyp(M(z,c));nb=hyp(N(B(x,z)))
 got=ei(ex,z,ai(nb,hm));bz=dne(ii(nb,mp(ne,got)))
 allb=ui(z,ii(hm,bz));contra=mp(hn,mp(ue(hs,y),allb))
 return ii(hs,ui(y,ii(hn,dne(ii(ne,contra)))))
@lru_cache(None)
def req_reverse(x,c):
 hp=hyp(reqp(x,c));goal=reqs(x,c);y=goal[1];body=goal[2];ha=hyp(body[1]);nb=hyp(N(body[2]))
 ex=mp(ue(hp,y),nb);z=fresh();hz=hyp(sub(form(ex)[2],form(ex)[1],z))
 contra=mp(ae(hz,0),mp(ue(ha,z),ae(hz,1)))
 by=dne(ii(nb,ee(ex,z,hz,contra)))
 return ii(hp,ui(y,ii(ha,by)))
def d_convert(y,c,p,forward):
 goal=dp(y,c) if forward else ds(y,c);u=goal[1];hs=hyp(S(u,y))
 got=mp(ue(p,u),hs)
 converted=mp(req_forward(u,c) if forward else req_reverse(u,c),got)
 return ui(u,ii(hs,converted))
@lru_cache(None)
def cl_forward(c):
 hs=hyp(cls(c));goal=clp(c);y=goal[1];hm=hyp(M(y,c));exgoal=goal[2][2]
 notallx=mp(ue(hs,y),hm);ex=notall(notallx);x=fresh();hx=hyp(sub(form(ex)[2],form(ex)[1],x))
 pd=negleft(hx);nb=negright(hx);converted=d_convert(y,c,pd,True)
 result=ee(ex,x,hx,ei(exgoal,x,ai(nb,converted)))
 return ii(hs,ui(y,ii(hm,result)))
@lru_cache(None)
def cl_reverse(c):
 hp=hyp(clp(c));goal=cls(c);y=goal[1];hm=hyp(M(y,c));allgoal=goal[2][2][1];ha=hyp(allgoal)
 ex=mp(ue(hp,y),hm);x=fresh();hx=hyp(sub(form(ex)[2],form(ex)[1],x))
 pd=d_convert(y,c,ae(hx,1),False);bx=mp(ue(ha,x),pd);f=mp(ae(hx,0),bx)
 result=ii(ha,ee(ex,x,hx,f))
 return ii(hp,ui(y,ii(hm,result)))
@lru_cache(None)
def seed_s(a):
 c=fresh();return N(All(c,I(cls(c),N(reqs(a,c)))))
@lru_cache(None)
def seed_p(a):
 c=fresh();return Ex(c,And(reqp(a,c),clp(c)))
def seed_forward(a):
 hs=hyp(seed_s(a));ex=notall(hs);c=fresh();hc=hyp(sub(form(ex)[2],form(ex)[1],c))
 cs=negleft(hc);rs=dne(negright(hc));rp=mp(req_forward(a,c),rs);cp=mp(cl_forward(c),cs)
 return ii(hs,ee(ex,c,hc,ei(seed_p(a),c,ai(rp,cp))))
def seed_reverse(a):
 hp=hyp(seed_p(a));allgoal=seed_s(a)[1];ha=hyp(allgoal);c=fresh();hc=hyp(sub(form(hp)[2],form(hp)[1],c))
 rs=mp(req_reverse(a,c),ae(hc,0));cs=mp(cl_reverse(c),ae(hc,1))
 out=ee(hp,c,hc,mp(mp(ue(ha,c),cs),rs))
 return ii(hp,ii(ha,out))

outs={'request_forward':req_forward('A','C'),'request_reverse':req_reverse('A','C'),
      'closure_forward':cl_forward('C'),'closure_reverse':cl_reverse('C'),
      'seed_forward':seed_forward('A'),'seed_reverse':seed_reverse('A')}
assert all(not ns[i]['opened'] for i in outs.values())

# Second pass reconstructs every logical rule and every eigenvariable condition.
def check(nodes,outputs,goals):
 for i,n in enumerate(nodes):
  r,p,ps,args,op=n['rule'],n['p'],n['parents'],n['args'],set(n['opened'])
  assert all(0<=j<i for j in ps)
  prior=lambda j:nodes[j]['p']
  opened=lambda j:set(nodes[j]['opened'])
  if r=='hyp':assert not ps and args==(i,) and op=={i}
  elif r=='mp':
   a,b=ps;assert prior(a)[0]=='imp' and eq(prior(a)[1],prior(b)) and eq(p,prior(a)[2]) and op==opened(a)|opened(b)
  elif r=='impI':
   q,=ps;h,=args;assert h<i and nodes[h]['rule']=='hyp' and eq(p,I(prior(h),prior(q))) and op==opened(q)-{h}
  elif r=='falseE':q,=ps;assert prior(q)==F and op==opened(q)
  elif r=='DNE':q,=ps;assert eq(prior(q),N(N(p))) and op==opened(q)
  elif r=='andI':a,b=ps;assert eq(p,And(prior(a),prior(b))) and op==opened(a)|opened(b)
  elif r=='andE':q,=ps;j,=args;assert j in [0,1] and prior(q)[0]=='and' and eq(p,prior(q)[j+1]) and op==opened(q)
  elif r=='allI':
   q,=ps;x,=args;assert eq(p,All(x,prior(q))) and op==opened(q) and all(x not in fv(prior(j)) for j in op)
  elif r=='allE':
   q,=ps;t,=args;f=prior(q);assert f[0]=='all' and eq(p,sub(f[2],f[1],t)) and op==opened(q)
  elif r=='exI':
   q,=ps;t,=args;assert p[0]=='ex' and eq(prior(q),sub(p[2],p[1],t)) and op==opened(q)
  elif r=='exE':
   e,q=ps;x,h=args;f=prior(e);assert h<i and nodes[h]['rule']=='hyp' and f[0]=='ex' and eq(prior(h),sub(f[2],f[1],x))
   assert eq(p,prior(q)) and op==opened(e)|(opened(q)-{h}) and x not in fv(f)|fv(p) and all(x not in fv(prior(j)) for j in op)
  else:raise AssertionError(('unknown rule',r))
 for name,i in outputs.items():assert not nodes[i]['opened'] and eq(nodes[i]['p'],goals[name])

goals={k:form(v) for k,v in outs.items()};check(ns,outs,goals)
def tup(v):
 if isinstance(v,list):return tuple(tup(x) for x in v)
 if isinstance(v,dict):return {k:tup(x) for k,x in v.items()}
 return v
raw=(json.dumps({'nodes':[{**n,'opened':sorted(n['opened'])} for n in ns],'outputs':outs,'goals':goals},separators=(',',':'))+'\n').encode()
assert len(raw)<3_000_000
stored=tup(json.loads(raw));check(stored['nodes'],stored['outputs'],stored['goals'])
bad=dict(stored['goals']);bad['seed_forward']=I(seed_s('A'),N(seed_p('A')))
try:check(stored['nodes'],stored['outputs'],bad)
except AssertionError:pass
else:raise AssertionError('altered target accepted')
(H/'safe-seed-fol-certificate.json').write_bytes(raw)
result={'status':'pass','nodes':len(ns),'bytes':len(raw),'sha256':hashlib.sha256(raw).hexdigest(),'outputs':list(outs),'rules':sorted(set(n['rule'] for n in ns)),
 'statement':'not forall C (ClosureSafe(C) -> not RequestSafe(A,C)) iff exists C (RequestPositive(A,C) and ClosurePositive(C)), where Positive uses the complemented matrix not B.',
 'eigenvariables_checked':True,'closed_outputs':True,'stored_replay':True,'altered_goal_rejected':True,
 'scope':'Classical first-order natural-deduction proof, independent of set axioms, choice and numeric coding. Predicates B,M,S are arbitrary. Source-formula environment normalization and code-to-named-formula identity are separate small interfaces.'}
(H/'safe-seed-fol-result.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result,indent=2))
