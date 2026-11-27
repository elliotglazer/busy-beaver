"""Bounded syntax checks only; does not pretend to construct native proofs."""
from pathlib import Path
from functools import lru_cache
import itertools,json,hashlib,datetime,math
H=Path(__file__).resolve().parent
TOP=('T',);BOT=('F',)
R=lambda a,b:('R',a,b)
I=lambda a,b:('I',a,b)
Q=lambda x,a:('Q',x,a)
@lru_cache(None)
def labels(a):
 if a[0]in'TF':return frozenset()
 if a[0]=='R':return frozenset(a[1:])
 if a[0]=='I':return labels(a[1])|labels(a[2])
 return labels(a[2])|{a[1]}
@lru_cache(None)
def free(a):
 if a[0]in'TF':return frozenset()
 if a[0]=='R':return frozenset(a[1:])
 if a[0]=='I':return free(a[1])|free(a[2])
 return free(a[2])-{a[1]}
@lru_cache(None)
def size(a):return 1 if a[0]in'TFR'else 1+size(a[2])+(size(a[1])if a[0]=='I'else 0)
@lru_cache(None)
def height(a):return 0 if a[0]in'TFR'else 1+max(height(a[2]),height(a[1])if a[0]=='I'else 0)
branches={}
def tick(k):branches[k]=branches.get(k,0)+1
@lru_cache(None)
def subst(a,x,y):
 if x==y:tick('same');return a
 k=a[0]
 if k in'TF':tick('constant');return a
 if k=='R':tick('atom');return R(*(y if v==x else v for v in a[1:]))
 if k=='I':tick('implication');return I(subst(a[1],x,y),subst(a[2],x,y))
 z,b=a[1:]
 if z==x:tick('shadow');return a
 if x not in free(b):tick('vacuous');return a
 if z!=y:tick('safe_quantifier');return Q(z,subst(b,x,y))
 tick('freshen_capture');w=1+max({0,x,y}|set(labels(b)));c=subst(b,y,w)
 return Q(w,subst(c,x,y))
def signature(a,stack=()):
 if a[0]in'TF':return a
 if a[0]=='R':return('R',)+tuple(('bound',stack.index(x))if x in stack else('free',x)for x in a[1:])
 if a[0]=='I':return('I',signature(a[1],stack),signature(a[2],stack))
 return('Q',signature(a[2],(a[1],)+stack))
pair=lambda a,b:(a+b)*(a+b+1)//2+b
@lru_cache(None)
def code(a):
 if a[0]=='T':return 0
 if a[0]=='F':return 1
 if a[0]=='R':return 4*pair(a[1],a[2])+1
 if a[0]=='I':return 4*pair(code(a[1]),code(a[2]))
 return 4*pair(code(a[2]),a[1])+2
def unpair(n):
 s=(math.isqrt(8*n+1)-1)//2;b=n-s*(s+1)//2;return s-b,b
def decode(n):
 if n==0:return TOP
 if n==1:return BOT
 a,b=unpair(n//4);tag=n%4
 if tag==0:return I(decode(a),decode(b))
 if tag==1:return R(a,b)
 if tag==2:return Q(b,decode(a))
 raise ValueError('primitive E is outside this carrier')
def positive(a):return a[0]!='T'and all(x>0 for x in labels(a))and(a[0]in'FR'or(positive(a[1])and positive(a[2])if a[0]=='I'else positive(a[2])))
def normalize(a):
 assert 0 not in free(a)
 nxt=[1+max({0}|set(labels(a)))]
 def zero_binders(f):
  if f[0]in'TFR':return f
  if f[0]=='I':return I(zero_binders(f[1]),zero_binders(f[2]))
  z,b=f[1:]
  if z==0:
   w=nxt[0];nxt[0]+=1;return Q(w,zero_binders(subst(b,0,w)))
  return Q(z,zero_binders(b))
 def top_replace(f):
  if f[0]=='T':return I(BOT,BOT)
  if f[0]in'FR':return f
  if f[0]=='I':return I(top_replace(f[1]),top_replace(f[2]))
  return Q(f[1],top_replace(f[2]))
 z=zero_binders(a);assert signature(z)==signature(a)
 out=top_replace(z);assert positive(out)and free(out)==free(a)
 return out
leaves=[TOP,BOT]+[R(i,j)for i,j in itertools.product(range(3),repeat=2)]
forms=leaves+[I(a,b)for a,b in itertools.product(leaves,repeat=2)]+[Q(z,a)for z in range(4)for a in leaves]
forms += [Q(1,Q(1,I(R(0,1),Q(0,R(0,2))))),Q(0,Q(0,R(0,0))),Q(2,Q(1,Q(0,R(0,1)))),Q(0,I(TOP,R(0,0)))]
checks=alphas=norms=0
for a in forms:
 assert code(decode(code(a)))==code(a)
 for x,y in itertools.product(range(4),repeat=2):
  b=subst(a,x,y);expected=(free(a)-{x})|({y}if x in free(a)else set())
  assert free(b)==expected and size(b)==size(a)and height(b)==height(a)
  assert max({0}|set(labels(b)))<=max({0,x,y}|set(labels(a)))+size(a)+1
  checks+=1
  if y not in(free(a)-{x}):assert signature(Q(x,a))==signature(Q(y,b));alphas+=1
 if 0 not in free(a):normalize(a);norms+=1
assert code(TOP)==code(I(TOP,TOP))==0 and code(BOT)==code(R(0,0))==1
assert TOP!=I(TOP,TOP)and BOT!=R(0,0)and free(BOT)!=free(R(0,0))
r={'utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'status':'BOUNDED_SYNTAX_CHECK_PASS','formulas':len(forms),'substitutions':checks,'safe_alpha_comparisons':alphas,'positive_frontends':norms,'branches':branches,'alias_checks':True,'script_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'scope':'Syntax/FV/capture/alias diagnostics only, not native proof certificates or a formal proof of the general algorithm.'}
(H/'r-only-capture-syntax-check.json').write_text(json.dumps(r,indent=2)+'\n');print(json.dumps(r))
