"""The Al-Johar six-law compact donor. Numerals are variable labels, not object constants."""
from pathlib import Path
import functools,sys,json,hashlib,types
p=Path(__file__).resolve().parent
from sf_backend import b, pa, E, R, I, Q, N
from collections import Counter
M=lambda x,y:R(y,x)
def fold(fn,items):
 if len(items)==1:return items[0]
 k=len(items)//2;return fn(fold(fn,items[:k]),fold(fn,items[k:]))
def quantify(fn,labels,f):
 for label in reversed(labels):f=fn(label,f)
 return f
A,B,X,y,a,c,k,r,t,h=map(str,range(10))
def pair(y,a,c):
 return Q(h,b.Iff(M(h,y),b.Or(E(h,a),E(h,c))))
def comp(params,rhs):
 return quantify(Q,params,b.Ex(X,Q(y,b.Iff(M(y,X),rhs))))
def exists(labels,f):return quantify(b.Ex,labels,f)
laws={
 "sheffer":comp([A,B],I(M(y,A),N(M(y,B)))),
 "singleton":comp([A],E(y,A)),
 "union":comp([A],b.Ex(k,b.And(M(k,A),M(y,k)))),
 "composition":comp([A,B],exists([a,c,k,r,t],fold(b.And,[pair(y,a,c),M(r,A),M(t,B),pair(r,a,k),pair(t,k,c)]))),
 "intersection":comp([],exists([a,c,k],fold(b.And,[pair(y,a,c),M(k,a),M(k,c)]))),
 "nonempty extensionality":quantify(Q,[A,B],I(b.Ex(y,M(y,A)),I(Q(y,b.Iff(M(y,A),M(y,B))),E(A,B)))),
}
# Reflexivity and transitivity complete the equality rules independently of the six set laws.
logical=[E("a","a"),I(E("a","b"),I(E("b","c"),E("a","c")))]
sym=I(E("a","b"),E("b","a"))
bundle=N(I(fold(b.And,list(laws.values())+logical),I(b.eq_vac,N(b.mem_vac))))
for f in laws.values():assert not b.free(f)
assert json.loads((p/"sf510.formulas.json").read_text()) == json.loads(json.dumps(dict(laws=laws,logical=logical)))
b.mac["R"]=b.sp.serial([b.mac["I"]]+[b.mac["+"]]*5)
for n in range(4,10):b.mac[str(n)]=b.balanced([b.mac["Z"]]+[b.mac["+"]]*n)
def compact(tokens):
 # Greedy repeated digrams. Bound zero-runs both inside each term and at assembly boundaries.
 words=[b.mac[t] for t in tokens]
 @functools.cache
 def depth0(x):
  return 0 if b.s.leaf(x) else 1+depth0(x[0])
 while True:
  counts=Counter((l,r) for l,r in zip(words,words[1:]) if depth0(l)<4)
  if not counts:break
  pair,count=counts.most_common(1)[0]
  if count<2:break
  new=[];i=0
  while i<len(words):
   if i+1<len(words) and (words[i],words[i+1])==pair:new.append(pair);i+=2
   else:new.append(words[i]);i+=1
  words=new
 @functools.cache
 def shape(i,j,z):
  if depth0(words[i])+z>6:return None
  if j==i+1:return words[i]
  if depth0(words[i])+z>=6:return None
  mid=(i+j)//2
  # Left run allowance decreases under descent. Prefer a smaller left subtree.
  pivots=[i+max(1,(j-i)//d) for d in (2,3,4,6,10,16,24,48,96,256,1024)]
  for k in dict.fromkeys(pivots):
   l=shape(i,k,z+1)
   if l is not None:
    r=shape(k,j,0)
    if r is not None:return (l,r)
  return None
 sol=shape(0,len(words),int(lo==1381));assert sol is not None
 return sol
popstack=b.sp.serial(b.sp.closed_forest(b.mac["I"],0,11))
def move_reg(src,dst):return (("CD",src),(("CI",dst),("CC",2)))
clear_a=(("CD",3),("CC",1))
def ops(xs):return b.balanced(xs)
# Split the primitives rather than placing a long macro under one decoder prefix.
b.mac.update(CLEARA=clear_a,TA=move_reg(1,3),POP=popstack,XT=move_reg(6,1),XA=move_reg(6,3))
def emit(f):
 if isinstance(f,str):return [f]
 op,l,r=f
 if op=="I" and r=="F" and isinstance(l,tuple) and l[0]=="I" and isinstance(l[1],tuple) and l[1][0]=="I":
  left,right=l[1][1:]
  if f==b.Iff(left,right) and len(pa.postfix(right))>=12 and not (b.free(left)|b.free(right)) & {"a","b","c"}:
   # Start with T=oldT. Save register A by pushing oldT and copying A to T.
   # Emitting right saves original A. Pop it back to T after installing the computed RHS in A.
   return ["c"]+emit(right)+["CLEARA","TA","POP","XT"]+emit(b.Iff(left,"c"))+["CLEARA","POP","XA"]
 if op=="Q":l,r=r,l
 return emit(l)+emit(r)+[op]

rep={}
for lo,hi in [(1085,1381),(1381,1677),(2258,3658)]:
 tokens=[t for f in (sym,bundle) for t in emit(f)] if lo==2258 else [t for t,_,_ in pa.tokenize(pa.tree,lo,hi)]
 emitter=compact(tokens);assert pa.flat(emitter)==tuple(v for token in tokens for v in pa.flat(b.mac[token]))
 rep[lo,hi]=emitter
tr=b.sp.apply_closed_splices(pa.tree,rep);rows=b.s.sites(tr)
assert b.s.graph_intervals(rows)==b.s.graph_arithmetic(rows)[0]
raw=b.s.compact(rows);assert raw == (p/"sf510.sites.json").read_bytes();print(b.s.metrics(tr),hashlib.sha256(raw).hexdigest(),flush=True)

before=b.s.graph_intervals(pa.rows);after=b.s.graph_intervals(rows);cursor=0;redirect={};retained={}
for i in range(len(pa.rows)):
 interval=next(((lo,hi,body) for (lo,hi),body in rep.items() if lo<=i<hi),None)
 if interval:
  lo,hi,body=interval
  if i==lo:redirect[i]=cursor;cursor+=b.sp.size(body)
 else:redirect[i]=cursor;retained[i]=cursor;cursor+=1
assert cursor==len(rows)
for i,j in retained.items():
 assert pa.rows[i][1:]==rows[j][1:]
 assert before[i][0]==after[j][0]
 assert tuple(redirect[t] for t in before[i][1])==tuple(after[j][1])
checks=0
for lo,hi in rep:
 toks=[t for f in (sym,bundle) for t in emit(f)] if lo==2258 else [t for t,_,_ in pa.tokenize(pa.tree,lo,hi)]
 base=redirect[lo]
 for tok in toks:
  macro=b.mac[tok];size=b.sp.size(macro);assert b.s.boundary(macro)==(0,0,False)
  ref=b.s.graph_intervals(b.s.sites((macro,("CH",None))))
  for i in range(size):
   assert ref[i][0]==after[base+i][0]
   assert tuple(base+j for j in ref[i][1])==tuple(after[base+i][1])
   checks+=1
  base+=size
 assert base==redirect[hi]
r=dict(outside=len(retained),inside=checks,sourceSha=hashlib.sha256((p/"sf510.sites.json").read_bytes()).hexdigest())
assert r == json.loads((p/"sf510-control.json").read_text())
def check(f):
 t="old-T";a="c";x=0;stack=["tail"]
 toks=emit(f)
 for tok in toks:
  if tok=="CLEARA":a=0
  elif tok=="TA":assert a==0;a,t=t,0
  elif tok=="POP":assert x==0;x=stack.pop()
  elif tok=="XT":assert t==0;t,x=x,0
  elif tok=="XA":assert a==0;a,x=x,0
  elif tok in ("I","R","E","Q"):
   l=stack.pop();t=(tok,t,l) if tok=="Q" else (tok,l,t)
  else:
   stack.append(t);t=a if tok=="c" else tok
 assert t==f and a=="c" and x==0 and stack==["tail","old-T"]
 return toks.count("TA")
semantic={k:check(f) for k,f in laws.items()};semantic["bundle"]=check(bundle);semantic["symmetry"]=check(sym)
assert semantic == json.loads((p/"sf510-sharing.json").read_text())
