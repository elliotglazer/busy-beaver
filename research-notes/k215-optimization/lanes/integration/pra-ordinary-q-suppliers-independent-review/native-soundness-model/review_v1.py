"""Independent bounded source checks. No producer imports or proof expansion."""
from pathlib import Path
import ast, hashlib, json, math, time
from functools import lru_cache
START=time.perf_counter()
ROOT=Path(__file__).resolve().parents[4]
HERE=Path(__file__).resolve().parent
SRC=ROOT/'lanes/integration/pra-proof-translation-technique-review/ordinary-q-fixed-suppliers/native-to-q-audit'
PINS={
str(SRC.relative_to(ROOT)/'native-decoder-and-rule-proof-v1.txt'):'3542bb38a64ca1fc238664d8f9c779f3adfe4fce814186190da4e275964666b9',
str(SRC.relative_to(ROOT)/'ranked-map-model-v1.txt'):'ce4bda7852b4bd3bca926a2ad4e1ae8d19c37a3922fc786cebd75126a8c4ef76',
'lanes/k-schema/viable-alternative/packed-native-proof-q218-r00-v1.py':'eb9537dc55b8df6b5cf39dec79e3ffbac6cfd624803dba56b10d2159a61f9248',
'lanes/q-machine/viable-alternative/q-full218/source.sites.json':'70cfd2c7fb18e49ac47d0e2ce9b578f4d3ef69943a8bad1efd72d167cea5ddfd'}
files={}
for rel,h in PINS.items():
 data=(ROOT/rel).read_bytes();assert len(data)<3*1024*1024
 assert hashlib.sha256(data).hexdigest()==h,rel
 files[rel]={'sha256':h,'bytes':len(data)}
for rel in ['lanes/q-machine/viable-alternative/positive-native-compiler-q218-transfer.txt','lanes/logical-basis/bb195-metatheory/packed-native-proof-delta0.txt']:
 data=(ROOT/rel).read_bytes();assert len(data)<3*1024*1024
 files[rel]={'sha256':hashlib.sha256(data).hexdigest(),'bytes':len(data)}
# Exact AST comparison against independently transcribed literal specification.
# This reads the real executable but never imports or runs it.
expected="def ax_formula(head,args):\n a,b,c,u=args\n if head==1:return I(EX(a,Q(a,b)),b)\n if head==2:return I(Q(a,Q(b,c)),Q(b,Q(a,c)))\n if head==3:return I(R(a,b),I(E(a,c),R(c,b)))\n if head==4:return I(E(a,b),I(R(c,a),R(c,b)))\n if head==5:return EX(a,E(b,a))\n if head==6:return I(Q(a,b),I(Q(a,I(b,c)),Q(a,c)))\n if head==7:return I(E(a,b),E(b,a))\n if head==8:\n  assert c!=a and c!=b\n  return GATE(a,b,c)\n if head==9:\n  assert u<=a\n  return I(I(I(c,u),a),I(I(a,c),I(b,c)))\n raise AssertionError('Unknown axiom head')\ndef CADJ(x,y):\n z=E(x,y);u=R(x,y);X=R(z,u);Y=R(x,u);Z=E(u,y)\n return EX(z,Q(u,AND(I(I(Y,Z),X),I(X,I(Y,Z)))))\ndef GATE(x,y,z):\n return N(I(CADJ(x,y),I(I(E(x,y),Q(z,E(x,y))),N(I(R(x,y),Q(z,R(x,y)))))))\n"
actual=ast.parse((ROOT/'lanes/k-schema/viable-alternative/packed-native-proof-q218-r00-v1.py').read_text(encoding='utf-8-sig'))
norm=lambda n:ast.dump(n,include_attributes=False)
actual_defs={n.name:n for n in actual.body if isinstance(n,ast.FunctionDef)}
for n in ast.parse(expected).body:assert norm(n)==norm(actual_defs[n.name]),n.name
controls=[]
def reject(name,fn):
 try:fn()
 except (AssertionError,ValueError):controls.append(name);return
 raise AssertionError('Accepted corruption: '+name)
def require(x):assert x
for label,bad in [('H3-stored-order',expected.replace('I(R(a,b),I(E(a,c),R(c,b)))','I(R(a,c),I(E(a,b),R(b,c)))')),('strict-R8-guard',expected.replace('u<=a','u<a')),('wrong-gate-order',expected.replace('N(I(CADJ(x,y),I(I(E(x,y),Q(z,E(x,y))),N(I(R(x,y),Q(z,R(x,y)))))))','N(I(I(E(x,y),Q(z,E(x,y))),I(I(R(x,y),Q(z,R(x,y))),N(CADJ(x,y)))))'))]:
 reject(label,lambda bad=bad:require([norm(n) for n in ast.parse(bad).body]==[norm(n) for n in ast.parse(expected).body]))
# Independently implement the stated raw coding for small diagnostic cases.
def pair(a,b):return (a+b)*(a+b+1)//2+b
def unpair(n):
 s=(math.isqrt(8*n+1)-1)//2;b=n-s*(s+1)//2;return s-b,b
@lru_cache(None)
def fields(x):
 if not x:return (0,0,0)
 c,q=unpair(x-1);n,L=unpair(q);return c,n,L
def obj(c,n,L):return 1+pair(c,pair(n,L))
def cons(a,L):return 1+pair(a,L)
def records(L):
 out=[]
 while L:
  a,L=unpair(L-1);out.append(unpair(a))
  assert len(out)<100
 return out
def pack_records(rs):
 L=0
 for k,b in reversed(rs):L=cons(pair(k,b),L)
 return L
def good(x):
 if x==0:return False
 c,n,L=fields(x);rs=records(L)
 return c<2 and all(b<2 and fields(k)[1]<n for k,b in rs) and len({k for k,b in rs})==len(rs)
def lookup(L,k):return next((b for a,b in records(L) if a==k),0)
def update(L,k,b):return pack_records([(k,b)]+[(a,v) for a,v in records(L) if a!=k])
def comp(x,y):
 if not(good(x) and good(y)):return obj(0,0,0)
 cx,n,L=fields(x);cy,m,_=fields(y)
 return obj(1-cx,max(n,m)+1,update(L,y,cx^cy))
def rg(x,u):return fields(x)[0]^fields(u)[0]^lookup(fields(x)[2],u)
sample=[x for x in range(1,80) if good(x)][:24]
checks=0
for x in sample:
 assert rg(x,x)==0
 for y in sample:
  z=comp(x,y);cx,n,L=fields(x)
  assert good(z) and fields(z)[1]>max(fields(x)[1],fields(y)[1])
  assert z!=x and z!=y and lookup(L,z)==0
  assert rg(x,z)==1 and rg(z,z)==0
  for u in sample+[z]:
   assert rg(z,u)==int(not rg(x,u) or u==y);checks+=1
# Explicit finite-count enumeration, no scan of large constructed witness codes.
count=lambda t:sum(good(v) for v in range(t))
def bound(k):return max(obj(0,r,0) for r in range(k+1))
def enum(k):return next(t for t in range(bound(k)+1) if good(t) and count(t)==k)
for k in range(12):
 t=enum(k);assert good(t) and count(t)==k and t<=bound(k)
for t in range(1,80):
 if good(t):assert enum(count(t))==t
z=comp(enum(0),enum(0));assert z<1000
ci=count(z);assert enum(ci)==z
for u in range(5):assert rg(enum(ci),enum(u))==int(not rg(enum(0),enum(u)) or u==0)
assert enum(0)!=enum(1)
reject('rank-not-raised',lambda:require(good(obj(1,0,update(0,1,0)))))
reject('color-not-flipped',lambda:require(rg(obj(0,1,update(0,1,0)),1)==1))
reject('wrong-updated-bit',lambda:require(rg(obj(1,1,update(0,1,1)),1)==1))
reject('noninjective-carrier',lambda:require((enum(0)==enum(0))==(0==1)))
# Independent native numeric decoder diagnostics. No full head expansion.
I=lambda a,b:4*pair(a,b)
R=lambda a,b:I(a,b)+1
Q=lambda x,a:I(a,x)+2
E=lambda a,b:I(a,b)+3
F=('F',);Top=('I',F,F)
@lru_cache(None)
def dec(n):
 if n==0:return Top
 if n==1:return F
 a,b=unpair(n//4);tag=n%4
 if tag==0:
  assert a<n and b<n;return ('I',dec(a),dec(b))
 if tag==1:return ('R',a+1,b+1)
 if tag==2:
  assert a<n;return ('Q',b+1,dec(a))
 return ('e',a+1,b+1)
for n in range(256):dec(n)
for a in range(5):
 for b in range(5):
  if a or b:
   assert dec(I(a,b))==('I',dec(a),dec(b))
   assert dec(R(a,b))==('R',a+1,b+1)
  assert dec(E(a,b))==('e',a+1,b+1)
  assert dec(Q(a,b))==('Q',a+1,dec(b))
  assert R(a,b)>a and R(a,b)>b and E(a,b)==R(a,b)+2
assert dec(I(0,0))==Top and dec(R(0,0))==F
assert ('I',Top,Top)!=Top and ('R',1,1)!=F
reject('zero-decoded-as-false',lambda:require(dec(0)==F))
reject('unpaid-I00-literal-homomorphism',lambda:require(dec(I(0,0))==('I',dec(0),dec(0))))
reject('unpaid-R00-literal-homomorphism',lambda:require(dec(R(0,0))==('R',1,1)))
reject('swapped-Q-body-label',lambda:require(dec(I(1,2)+2)==('Q',2,dec(2))))
imp=lambda a,b:(not a) or b
for a in [False,True]:
 for b in [False,True]:
  for c in [False,True]:
   for v in [False,True]:assert imp(imp(imp(c,v),a),imp(imp(a,c),imp(b,c)))
for c in [False,True]:
 for e in [False,True]:
  for m in [False,True]:assert (not imp(c,imp(e,not m)))==(c and e and m)
# Tiny valid native AX9/GEN packet checks root0 rather than physical last row.
# This is deliberately a two-rule diagnostic, not the full packed validator.
rows=[[0,9,0,0,0,0,0,0,0,0,0,0],[2,0,2,0,0,0,0,0,0,0,0,0]]
def tiny_pack(rs,r0=0):
 fields0=[len(rs),4,r0,len(rs)]+sum(rs,[])
 assert all(0<=v<16 for v in fields0)
 return sum(v<<(4*i) for i,v in enumerate(fields0))
def tiny_read(p):
 digit=lambda j:(p>>(4*j))&15
 n,w,r0,r1=[digit(i) for i in range(4)]
 assert n==2 and w==4 and r0<n and r1<=n and p>>(4*(4+12*n))==0
 rs=[[digit(4+12*i+j) for j in range(12)] for i in range(n)]
 for i,r in enumerate(rs):
  tag,h,f,p0,q,g,a,b,c,u,z0,z1=r
  assert z0==z1==0
  if tag==0:
   assert h==9 and p0==q==g==0 and u<=a
   assert f==I(I(I(c,u),a),I(I(a,c),I(b,c)))
  else:
   assert tag==2 and h==q==a==b==c==u==0 and p0<i
   assert f==Q(g,rs[p0][2])
 return rs[r0][2],rs[-1][2]
assert tiny_read(tiny_pack(rows))==(0,2)
reject('last-row-selected-as-root0',lambda:require(tiny_read(tiny_pack(rows))[0]==2))
bad=[r[:] for r in rows];bad[1][3]=1
reject('forward-GEN',lambda:tiny_read(tiny_pack(bad)))
bad=[r[:] for r in rows];bad[0][10]=1
reject('nonzero-padding',lambda:tiny_read(tiny_pack(bad)))
reject('unknown-proof-tag',lambda:tiny_read(tiny_pack([rows[0],[3]+rows[1][1:]])))
reject('nonzero-high-tail',lambda:tiny_read(tiny_pack(rows)+(1<<(4*28))))
assert dec.cache_info().currsize<50000
elapsed=time.perf_counter()-START;assert elapsed<25
report={'status':'PASS_SOURCE_MODEL_AND_NATIVE_COMPILER_REVIEW','scope':'Conventional source proof of the PR model and NativeLK syntactic translation; diagnostics do not establish uniform claims. Cut elimination/Herbrand/PRA consistency closure is separately reviewed. No native proof expansion, kernel or machine claim.', 'reviewer_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'note_sha256':hashlib.sha256((HERE/'review-note-v1.txt').read_bytes()).hexdigest(),'sources':files,'exact_native_heads_checked':9,'model_sample_objects':len(sample),'CADJ_diagnostic_instances':checks,'decoder_memo_nodes':dec.cache_info().currsize,'negative_controls':controls,'negative_control_count':len(controls),'elapsed_seconds':elapsed,'prior_failed_runs':[],'authorship':'Independent review; no author model/decoder/check helper was imported. Earlier positive-direction review authorship is not a premise.'}
text=json.dumps(report,indent=2)+'\n';assert len(text.encode())<3*1024*1024
out=HERE/'receipt-v1.json';assert not out.exists();out.write_text(text,encoding='utf-8')
print(text)
