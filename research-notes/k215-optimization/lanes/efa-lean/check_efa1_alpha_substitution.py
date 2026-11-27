"""Small independent regressions for the frozen EFA1 partial syntax and proof recipes."""
from pathlib import Path
import json,hashlib,time,random,datetime
START=time.monotonic();ROOT=Path(__file__).resolve().parents[2]
proof=ROOT/'review/efa1-alpha-substitution-source.txt';manifest=ROOT/'review/efa1-alpha-substitution-source.json'
assert hashlib.sha256(proof.read_bytes()).hexdigest()=='207e5fa19c5ae551ec60fca3e059983e0bfc58f760c4e4f1b2e65e39a13bb50f'
m=json.loads(manifest.read_bytes())
for i in m['inputs']:assert hashlib.sha256((ROOT/i['path']).read_bytes()).hexdigest()==i['sha256']
V=lambda i:('var',i);Z=('zero',);F=('falsum',);I=lambda a,b:('imp',a,b);Q=lambda i,a:('all',i,a);Eq=lambda a,b:('eq',a,b)
def tv(t):
 if t[0]=='zero':return []
 if t[0]=='var':return [t[1]]
 if t[0]=='succ':return tv(t[1])
 return tv(t[1])+tv(t[2])
def fv(a):
 if a[0]=='falsum':return []
 if a[0]in('eq','lt'):return tv(a[1])+tv(a[2])
 if a[0]=='imp':return fv(a[1])+fv(a[2])
 return [x for x in fv(a[2])if x!=a[1]]
def names(a):
 if a[0]=='falsum':return set()
 if a[0]in('eq','lt'):return set(tv(a[1])+tv(a[2]))
 if a[0]=='imp':return names(a[1])|names(a[2])
 return names(a[2])|{a[1]}
def st(t,x,u):
 if t[0]=='zero':return t
 if t[0]=='var':return u if t[1]==x else t
 return (t[0],*[st(z,x,u)for z in t[1:]])
def sf(a,x,u):
 if a[0]=='falsum':return a
 if a[0]in('eq','lt'):return (a[0],st(a[1],x,u),st(a[2],x,u))
 if a[0]=='imp':
  b,c=sf(a[1],x,u),sf(a[2],x,u);return None if b is None or c is None else I(b,c)
 j,c=a[1:]
 if j==x or x not in fv(c):return a
 if j in tv(u):return None
 b=sf(c,x,u);return None if b is None else Q(j,b)
# Finite actual logical constructor checking, including the frozen minor-first MP.
def concl(p,ctx=frozenset()):
 k=p[0]
 if k=='hyp':assert p[1]in ctx;return p[1]
 if k=='k':a,b=p[1:];return I(a,I(b,a))
 if k=='s':a,b,c=p[1:];return I(I(a,I(b,c)),I(I(a,b),I(a,c)))
 if k=='mp':
  a=concl(p[1],ctx);major=concl(p[2],ctx);assert major[0]=='imp'and major[1]==a;return major[2]
 if k=='instantiate':
  x,a,b,t=p[1:];assert sf(a,x,t)==b;return I(Q(x,a),b)
 if k=='generalize':x,d=p[1:];assert not ctx;return Q(x,concl(d))
 assert k=='export';x,a,b=p[1:];assert x not in fv(a);return I(Q(x,I(a,b)),I(a,Q(x,b)))
def mp(minor,major):return ('mp',minor,major)
def identity(a):return mp(('k',a,a),mp(('k',a,I(a,a)),('s',a,I(a,a),a)))
def deduct(x,p,ctx):
 f=concl(p,ctx)
 if p[0]=='hyp'and f==x:return identity(x)
 if p[0]!='mp':return mp(p,('k',f,x))
 minor,major=p[1:];a=concl(minor,ctx)
 return mp(deduct(x,minor,ctx),mp(deduct(x,major,ctx),('s',x,a,f)))
A,Ap,B,Bp=[Eq(V(i),Z)for i in range(4)]
p,q,r,t=I(Ap,A),I(B,Bp),I(A,B),Ap
trace=mp(mp(mp(('hyp',t),('hyp',p)),('hyp',r)),('hyp',q));ctx={p,q,r,t}
for x in(t,r,q,p):trace=deduct(x,trace,ctx);ctx=ctx-{x}
assert concl(trace)==I(p,I(q,I(r,I(Ap,Bp))))
assert sf(Q(1,Eq(V(0),V(1))),0,V(1)) is None
assert sf(Q(1,Eq(V(2),V(1))),0,V(1))==Q(1,Eq(V(2),V(1)))
assert sf(Q(0,Eq(V(0),V(1))),0,V(1))==Q(0,Eq(V(0),V(1)))
rng=random.Random(195303)
def term(d):
 if d==0:return Z if rng.randrange(4)==0 else V(rng.randrange(4))
 k=rng.choice(['var','zero','succ','add','mul','pow'])
 if k=='var':return V(rng.randrange(4))
 if k=='zero':return Z
 return (k,term(d-1))if k=='succ'else(k,term(d-1),term(d-1))
def form(d):
 k=rng.choice(['falsum','eq','lt']if d==0 else ['eq','lt','imp','all','all'])
 if k=='falsum':return F
 if k in('eq','lt'):return(k,term(2),term(2))
 if k=='imp':return I(form(d-1),form(d-1))
 return Q(rng.randrange(4),form(d-1))
cases=[Q(0,Q(0,Eq(V(0),V(1)))),Q(1,Q(0,Eq(V(0),V(1)))),Q(1,Eq(V(2),V(1))),I(Q(0,Eq(V(0),V(1))),Eq(V(0),Z))]+[form(4)for _ in range(600)]
checks=0
for a in cases:
 for x in range(4):
  assert sf(a,x,V(x))==a
  y=max(names(a)|{x})+1;b=sf(a,x,V(y));assert b is not None and sf(b,y,V(x))==a and x not in fv(b)and y not in fv(a)
  forward=mp(('generalize',y,('instantiate',x,a,b,V(y))),('export',y,Q(x,a),b))
  reverse=mp(('generalize',x,('instantiate',y,b,a,V(x))),('export',x,Q(y,b),a))
  assert concl(forward)==I(Q(x,a),Q(y,b))and concl(reverse)==I(Q(y,b),Q(x,a))
  if x not in fv(a):assert sf(a,x,term(2))==a
  checks+=1
# Exact staged swap and noninjective test with compound power terms and fresh binders.
a=I(Eq(V(0),V(1)),Q(8,Eq(('pow',V(0),V(8)),V(1))))
b=sf(sf(a,0,V(9)),1,V(10));b=sf(sf(b,9,V(1)),10,V(0));assert b==I(Eq(V(1),V(0)),Q(8,Eq(('pow',V(1),V(8)),V(0))))
u=('add',V(2),Z);b=sf(sf(a,0,V(9)),1,V(10));b=sf(sf(b,9,u),10,u);assert b==I(Eq(u,u),Q(8,Eq(('pow',u,V(8)),u)))
assert time.monotonic()-START<25
report={'status':'BOUNDED_SYNTAX_AND_FINITE_LOGICAL_RECIPE_CHECK_PASS','scope':'Regressions only; the universal conventional proof is separately reviewed. No Lean, no completeness or full refutation adapter claim.','source_sha256':m['proof']['sha256'],'manifest_sha256':hashlib.sha256(manifest.read_bytes()).hexdigest(),'inputs':m['inputs'],'formulas':len(cases),'self_fresh_inverse_alpha_cases':checks,'specific_edges':['capture rejected','no-free short circuit','binder-equals-x short circuit','nested shadowing','staged swap','noninjective compound term substitution'],'finite_KS_implication_congruence_checked':True,'seconds':time.monotonic()-START,'checker_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
p=Path(__file__).with_name('efa1-alpha-substitution-independent-check.json');p.write_text(json.dumps(report,indent=2)+'\n',encoding='utf-8');print(json.dumps({'status':report['status'],'cases':checks,'seconds':report['seconds'],'sha256':hashlib.sha256(p.read_bytes()).hexdigest()}))
