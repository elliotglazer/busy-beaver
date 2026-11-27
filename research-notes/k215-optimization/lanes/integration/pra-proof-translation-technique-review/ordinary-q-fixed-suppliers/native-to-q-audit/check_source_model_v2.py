"""Bounded source and model controls; no proof replay or uniform metatheory check."""
from pathlib import Path
import ast, hashlib, itertools, json, math, time
from functools import lru_cache
START=time.perf_counter()
ROOT=Path.cwd(); OUT=Path(__file__).resolve().parent
PINS={
 'lanes/q-machine/viable-alternative/q-full218/source.sites.json':'70cfd2c7fb18e49ac47d0e2ce9b578f4d3ef69943a8bad1efd72d167cea5ddfd',
 'lanes/k-schema/viable-alternative/packed-native-proof-q218-r00-v1.py':'eb9537dc55b8df6b5cf39dec79e3ffbac6cfd624803dba56b10d2159a61f9248',
 'lanes/k-schema/viable-alternative/complement-adjunction-interpretation.txt':'e890ab6dc422afbc0820e54e6888f44dc51e84f32888c2539f90acb6ca65a931',
 'lanes/logical-basis/bb195-metatheory/complement-adjunction-review.txt':'e82efb44ddb59562c877791d0ff249ebe1f222292bb9661a9cf508e47d6ddeb0',
 'review/cadj-conventional-review.txt':'9c79acc1515d68b21c34ca971e11d33ea374467b7d97286fd5c55f383145698d',
 'lanes/logical-basis/bb195-metatheory/ordinary-q-flat-verifier.py':'25ad17631deb177a4f53f0c2a6850d8843b66bafb217e2dbfe5d6535b7fb3284',
 'lanes/integration/pra-proof-translation-technique-review/ordinary-q-proof-code-alignment.txt':'d347c335ddf7415b463d695f9684639f3c6cb8ebf32e462f61287fed97aef788',
}
# The ordinary G-code note may be in its metatheory source lane.
if not (ROOT/next(k for k in PINS if k.endswith('ordinary-q-proof-code-alignment.txt'))).exists():
 old=next(k for k in PINS if k.endswith('ordinary-q-proof-code-alignment.txt'))
 val=PINS.pop(old)
 candidates=list(ROOT.glob('lanes/**/ordinary-q-proof-code-alignment.txt'))
 assert len(candidates)==1
 PINS[candidates[0].relative_to(ROOT).as_posix()]=val
for p,h in PINS.items(): assert hashlib.sha256((ROOT/p).read_bytes()).hexdigest()==h,p
for p in ['lanes/logical-basis/bb195-metatheory/packed-native-proof-delta0.txt',
 'lanes/q-machine/viable-alternative/positive-native-compiler-q218-transfer.txt',
 'review/cadj-conventional-review.json',
 'lanes/integration/pra-proof-translation-technique-review/ordinary-q-next-dependency-map.txt']:
 PINS[p]=hashlib.sha256((ROOT/p).read_bytes()).hexdigest()
prior=json.loads((ROOT/'review/cadj-conventional-review.json').read_text())
assert prior['weak_base_compiler'] is False
p=ROOT/'lanes/k-schema/viable-alternative/packed-native-proof-q218-r00-v1.py'
tree=ast.parse(p.read_text(encoding='utf-8-sig'))
names={'I','Q','R','E','N','EX','AND','CADJ','GATE','ax_formula','ax','gen','row_valid','pack','unpack','check'}
body=[n for n in tree.body if isinstance(n,ast.FunctionDef) and n.name in names]
ns={'MAX_BITS':1<<21,'MAX_ROWS':128,'AX':0,'MP':1,'GEN':2,'ARITY':{1:2,2:3,3:3,4:3,5:2,6:3,7:2,8:3,9:4}}
exec(compile(ast.Module(body=body,type_ignores=[]),str(p),'exec'),ns)
def pair(a,b): return (a+b)*(a+b+1)//2+b
def unpair(n):
 s=(math.isqrt(8*n+1)-1)//2; b=n-s*(s+1)//2
 return s-b,b
F=('F',); T=('T',)
def im(a,b): return ('I',a,b)
def qa(x,a): return ('Q',x+1,a)
def ra(x,y): return ('R',x+1,y+1)
def ea(x,y): return ('e',x+1,y+1)
def neg(a): return im(a,F)
def ex(x,a): return neg(qa(x,neg(a)))
def both(a,b): return neg(im(a,neg(b)))
@lru_cache(None)
def dec(n):
 if n==0:return T
 if n==1:return F
 a,b=unpair(n//4)
 if n%4==0:return im(dec(a),dec(b))
 if n%4==1:return ra(a,b)
 if n%4==2:return qa(b,dec(a))
 return ea(a,b)
def norm(a):
 if a==ra(0,0):return F
 if a[0]=='I':
  b,c=norm(a[1]),norm(a[2]); return T if b==T and c==T else im(b,c)
 if a[0]=='Q':return ('Q',a[1],norm(a[2]))
 return a
I,Q,R,E=ns['I'],ns['Q'],ns['R'],ns['E']
ctor=0
for a,b in itertools.product(range(9),repeat=2):
 assert norm(dec(I(a,b)))==norm(im(dec(a),dec(b)))
 assert norm(dec(Q(a,b)))==norm(qa(a,dec(b)))
 assert norm(dec(R(a,b)))==norm(ra(a,b))
 assert dec(E(a,b))==ea(a,b)
 ctor+=4
def expected(h,a,b,c,u):
 A,B,C,V=map(dec,(a,b,c,u))
 if h==1:return im(ex(a,qa(a,B)),B)
 if h==2:return im(qa(a,qa(b,C)),qa(b,qa(a,C)))
 if h==3:return im(ra(a,b),im(ea(a,c),ra(c,b)))
 if h==4:return im(ea(a,b),im(ra(c,a),ra(c,b)))
 if h==5:return ex(a,ea(b,a))
 if h==6:return im(qa(a,B),im(qa(a,im(B,C)),qa(a,C)))
 if h==7:return im(ea(a,b),ea(b,a))
 if h==8:
  z,t=E(a,b),R(a,b); X,Y,Z=ra(z,t),ra(a,t),ea(t,b)
  ca=ex(z,qa(t,both(im(im(Y,Z),X),im(X,im(Y,Z)))))
  ev=im(ea(a,b),qa(c,ea(a,b))); mv=im(ra(a,b),qa(c,ra(a,b)))
  return neg(im(ca,im(ev,neg(mv))))
 return im(im(im(C,V),A),im(im(A,C),im(B,C)))
heads=0
for h in range(1,10):
 ar=ns['ARITY'][h]
 for args in itertools.product(range(3),repeat=ar):
  aa=list(args)+[0]*(4-ar)
  if h==8 and (aa[2]==aa[0] or aa[2]==aa[1]):continue
  if h==9 and aa[3]>aa[0]:continue
  v=ns['ax_formula'](h,aa)
  assert norm(dec(v))==norm(expected(h,*aa)),(h,args)
  heads+=1
for a,b,c,u in itertools.product([False,True],repeat=4):
 imp=lambda x,y:not x or y
 assert imp(imp(imp(c,u),a),imp(imp(a,c),imp(b,c)))
# Exact source row framing, including code0 and selected root0 not last.
rows=[ns['ax'](9,0,0,0,0)]; rows.append(ns['gen'](rows,0,0))
v,w=ns['pack'](rows,roots=(0,2)); assert ns['check'](v,w)==[0]
controls=[]
def reject(name,action):
 try: action()
 except (AssertionError,ValueError):controls.append(name);return
 raise AssertionError('control accepted: '+name)
reject('R8 strict dominance corruption',lambda:ns['ax'](9,0,0,0,1))
reject('gate freshness corruption',lambda:ns['ax'](8,0,1,0))
assert ns['ax'](9,1,0,0,1)[0]==0
bad=[r[:] for r in rows];bad[1][3]=1;assert not ns['row_valid'](bad,1);controls.append('forward GEN reference')
bad=[r[:] for r in rows];bad[0][10]=1;assert not ns['row_valid'](bad,0);controls.append('nonzero padding')
assert dec(0)!=F and dec(1)!=ra(0,0);controls+=['wrong zero interpretation','unpaid R00 interpretation']
assert dec(Q(2,0))!=qa(0,dec(2));controls.append('Q label-body reversal')
# Ranked finite map model. Codes are small samples, never unbounded enumeration.
def cons(x,L):return 1+pair(x,L)
def entries(L):
 out=[]
 while L:
  v,L=unpair(L-1);out.append(unpair(v))
 return out
def obj(c,n,L=0):return 1+pair(c,pair(n,L))
def fields(x):
 if not x:return (0,0,0)
 c,z=unpair(x-1);n,L=unpair(z);return c,n,L
@lru_cache(None)
def good(x):
 c,n,L=fields(x);es=entries(L)
 return x>0 and c<2 and len({k for k,b in es})==len(es) and all(b<2 and fields(k)[1]<n for k,b in es)
def lookup(L,k):return next((b for q,b in entries(L) if q==k),0)
def update(L,k,b):
 out=0
 for q,v in reversed([(q,v) for q,v in entries(L) if q!=k]):out=cons(pair(q,v),out)
 return cons(pair(k,b),out)
def rel(x,u):
 a,n,L=fields(x);return a^fields(u)[0]^lookup(L,u)
def comp(x,y):
 a,n,L=fields(x);b,m,_=fields(y)
 return obj(1-a,max(n,m)+1,update(L,y,a^b))
gs=[];cursor=0
for k in range(8):
 bound=max(obj(0,r) for r in range(k+1))
 while cursor<=bound and not good(cursor):cursor+=1
 assert cursor<=bound
 gs.append(cursor);cursor+=1
for k,x in enumerate(gs):assert good(x) and sum(good(t) for t in range(x))==k
objects=gs+[comp(x,y) for x,y in itertools.product(gs[:3],repeat=2)]
checks=0
for x,y in itertools.product(objects,repeat=2):
 z=comp(x,y);assert good(z)
 for u in objects+[z]:
  assert rel(u,u)==0
  assert rel(z,u)==int(not rel(x,u) or u==y)
  checks+=1
x,y,u=gs[0],gs[1],gs[2]
z=comp(x,y);cz,nz,Lz=fields(z)
assert rel(obj(1-cz,nz,Lz),y)!=1;controls.append('missing color flip')
assert rel(obj(cz,nz,update(Lz,y,lookup(Lz,y)^1)),y)!=1;controls.append('wrong updated bit')
assert not good(obj(cz,fields(y)[1],Lz));controls.append('insufficient new rank')
assert not good(obj(cz,nz,cons(pair(y,0),cons(pair(y,1),0))));controls.append('duplicate map key')
assert not any(good(t) for t in range(1));controls.append('empty enumeration bound')
# Pin final source proofs and all exact local inputs; no self-referential hash.
for name in ['native-decoder-and-rule-proof-v1.txt','ranked-map-model-v1.txt','pra-cut-elimination-consistency-v3.txt']:
 p=OUT/name;assert p.stat().st_size<3*1024*1024
 PINS[p.relative_to(ROOT).as_posix()]=hashlib.sha256(p.read_bytes()).hexdigest()
report={'status':'BOUNDED_SOURCE_MODEL_CONTROLS_PASS','source_pins':PINS,'constructor_cases':ctor,'native_head_cases':heads,'model_relation_cases':checks,'negative_controls':controls,'seconds':time.perf_counter()-START,'checker_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'scope':'Source and small model controls only. No native replay, no cut-elimination run, no finite-test proof of the uniform PRA claims.'}
assert report['seconds']<8
(OUT/'source-model-check-v2.json').write_text(json.dumps(report,indent=2)+'\n',encoding='utf-8')
print(json.dumps({k:report[k] for k in ['status','constructor_cases','native_head_cases','model_relation_cases','negative_controls','seconds','checker_sha256']},indent=2))
