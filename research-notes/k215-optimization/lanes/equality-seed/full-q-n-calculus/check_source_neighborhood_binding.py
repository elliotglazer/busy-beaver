"""Small binding-incidence diagnostic, not native proof production."""
from pathlib import Path
from datetime import datetime,timezone
import hashlib,json,random
H=Path(__file__).resolve().parent
ROOT=H.parents[2]
pins={
'lanes/k-schema/viable-alternative/source-substitution-neighborhood-binding-proof.txt':'42903c7300f6ab5f530f078d4d520233d92d3fdd9b96f219e55bc4af2e5fa9ff',
'lanes/k-schema/viable-alternative/source-translation-alpha-coherence-next.txt':'c68777550af5e3328a5a66b456155841d2c18dd3f0735f85dc6e2ecdfa02d30d'}
for f,p in pins.items(): assert hashlib.sha256((ROOT/f).read_bytes()).hexdigest()==p
F=('F',)
def I(a,b):return ('I',a,b)
def Q(x,a):return ('Q',x,a)
def R(x,y):return ('R',x,y)
def N(a):return I(a,F)
def And(a,b):return N(I(a,N(b)))
def Iff(a,b):return And(I(a,b),I(b,a))
def labs(a):
 if a[0]=='F':return set()
 if a[0] in ('R','Eq'):return set(a[1:])
 if a[0]=='I':return labs(a[1])|labs(a[2])
 return {a[1]}|labs(a[2])
def fv(a):
 if a[0]=='F':return set()
 if a[0] in ('R','Eq'):return set(a[1:])
 if a[0]=='I':return fv(a[1])|fv(a[2])
 return fv(a[2])-{a[1]}
def size(a):return 1 if a[0] in ('F','R','Eq') else 1+size(a[2])+(size(a[1]) if a[0]=='I' else 0)
def height(a):return 0 if a[0] in ('F','R','Eq') else 1+max(height(a[2]),height(a[1]) if a[0]=='I' else 0)
def sub(a,x,y):
 if x==y or a[0]=='F':return a
 if a[0] in ('R','Eq'):return (a[0],)+(tuple(y if z==x else z for z in a[1:]))
 if a[0]=='I':return I(sub(a[1],x,y),sub(a[2],x,y))
 z,b=a[1:]
 if z==x or x not in fv(b):return a
 if z!=y:return Q(z,sub(b,x,y))
 w=1+max({x,y}|labs(b))
 return Q(w,sub(sub(b,z,w),x,y))
def expand(a,q):
 if a[0] in ('F','R'):return a
 if a[0]=='Eq':
  i,j=a[1:]
  return And(Q(q,Iff(R(i,q),R(j,q))),Q(q,Iff(R(q,i),R(q,j))))
 if a[0]=='I':return I(expand(a[1],q),expand(a[2],q))
 return Q(a[1],expand(a[2],q))
def sig(a,env=()):
 if a[0]=='F':return a
 if a[0] in ('R','Eq'):
  return (a[0],)+tuple(('b',env.index(i)) if i in env else ('f',i) for i in a[1:])
 if a[0]=='I':return I(sig(a[1],env),sig(a[2],env))
 return ('Q',sig(a[2],(a[1],)+env))
def norm(a,base,d=0):
 if a[0] in ('F','R'):return a
 if a[0]=='I':return I(norm(a[1],base,d),norm(a[2],base,d))
 x,b=a[1:];w=base+d
 assert w not in labs(b)
 return Q(w,norm(sub(b,x,w),base,d+1))
rng=random.Random(0x195)
def gen(depth):
 k=rng.randrange(5 if depth else 3)
 if k==0:return F
 if k in (1,2):return (('R' if k==1 else 'Eq'),rng.randrange(1,5),rng.randrange(1,5))
 if k==3:return I(gen(depth-1),gen(depth-1))
 return Q(rng.randrange(1,5),gen(depth-1))
forms=[Q(2,('Eq',1,2)),Q(2,Q(2,('Eq',1,2))),Q(2,I(('Eq',1,2),Q(3,('Eq',2,3))))]
forms += [gen(4) for _ in range(240)]
cases=different=0
macro=expand(('Eq',1,2),5)
assert size(macro)==29 and height(macro)==8
for a in forms:
 for x,y in ((1,2),(2,1),(3,3),(4,2)):
  b=sub(a,x,y);q=max({x,y}|labs(a)|labs(b))+1
  c=sub(expand(a,q),x,y);d=expand(b,q)
  assert fv(expand(a,q))==fv(a) and fv(d)==fv(b)
  assert size(expand(a,q))<=29*size(a)
  assert height(expand(a,q))<=height(a)+8
  assert sig(c)==sig(d)
  base=max(labs(c)|labs(d)|{0})+1
  nc,nd=norm(c,base),norm(d,base)
  assert nc==nd and sig(c)==sig(nc) and sig(d)==sig(nd)
  if c!=d:different+=1
  cases+=1
# Input-fresh q=3 becomes the fresh source binder and captures Eq copies.
a=Q(2,('Eq',1,2));b=sub(a,1,2);assert 3 not in labs(a) and 3 in labs(b)
assert sig(sub(expand(a,3),1,2))!=sig(expand(b,3))
# Omitting capture repair also changes bound incidence.
assert sig(Q(2,('Eq',2,2)))!=sig(b)
result={'utc':datetime.now(timezone.utc).isoformat(),'status':'BOUNDED_BINDING_COMPARISON_PASS','source_pins':pins,'cases':cases,'named_outputs_differ':different,'macro_nodes':29,'macro_height':8,'negative_controls':['input_only_probe_freshness','capture_repair_omitted'],'scope':'Finite syntax diagnostics supplement the conventional structural proof. No native certificate generation, numeric proof expansion, or internal arithmetic totality claim.'}
(H/'source-neighborhood-binding-check.json').write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
print(json.dumps(result))
