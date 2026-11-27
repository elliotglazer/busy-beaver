"""Small independent audit of the ground Q calculus valuation obstruction.
Not a Rocq/Lean/B proof certificate or a literal Turing-machine proof.
Does not import or mutate the other research lane.
"""
import json, hashlib, itertools
from pathlib import Path
from math import isqrt
from functools import lru_cache
BASE=Path(__file__).resolve().parent
AXPATH=BASE.parent/'q-machine'/'q-axioms.json'
AX=json.loads(AXPATH.read_text())
assert [a[0] for a in AX]==['PS','P0','predecessor','plus_zero','plus_successor','times_zero','times_successor','common_origin','app_congruence','rho8']
def C(x,y): return (x+y)*(x+y+1)+2*y
def unpair(n):
    s=(isqrt(8*n+1)-1)//2
    y=n-s*(s+1)//2
    return s-y,y

def app(h,v):
    if h==1:return v+1
    if h==3:return max(v-1,0)
    if h==5:return 8*v+2
    if h==7:return 8*v+4
    if h%8==2:return (h-2)//8+v
    if h%8==4:return (h-4)//8*v
    return 0

# Independent exact polynomial normalization, monomials k^i v^j.
def const(n):return {(0,0):n} if n else {}
def add(a,b):
    r=dict(a)
    for m,c in b.items():r[m]=r.get(m,0)+c
    return {m:c for m,c in r.items() if c}
def scale(a,n):return {m:c*n for m,c in a.items() if c*n}
def mul(a,b):
    r={}
    for (i,j),c in a.items():
      for (h,k),d in b.items():r[i+h,j+k]=r.get((i+h,j+k),0)+c*d
    return {m:c for m,c in r.items() if c}
def cp(x,y):
    z=add(x,y)
    return add(mul(z,add(z,const(1))),scale(y,2))
k={(1,0):1};v={(0,1):1}
polys={
 'head1':add(cp(const(1),v),scale(add(v,const(1)),-1)),
 'head3_using_pred_v_le_v':add(cp(const(3),v),scale(v,-1)),
 'head5':add(cp(const(5),v),scale(add(scale(v,8),const(2)),-1)),
 'head7':add(cp(const(7),v),scale(add(scale(v,8),const(4)),-1)),
 'head8k2':add(cp(add(scale(k,8),const(2)),v),scale(add(k,v),-1)),
 'head8k4':add(cp(add(scale(k,8),const(4)),v),scale(mul(k,v),-1)),
}
for name,poly in polys.items():assert all(c>=0 for c in poly.values()),name

@lru_cache(None)
def term(c):
    if c==0:return (0,1)
    if c%2:return (c if c in (1,3,5,7) else 0,1)
    x,y=unpair(c//2)
    assert x<c and y<c
    vx,nx=term(x);vy,ny=term(y)
    value=app(vx,vy);nodes=1+nx+ny
    assert value<=c
    assert nodes<=2*c.bit_length()+1
    return value,nodes

@lru_cache(None)
def truth(c):
    if c==0:return True,1
    x,y=unpair(c//2)
    assert x<c and y<c
    if c%2:
      vx,nx=term(x);vy,ny=term(y)
      result=vx==vy
    else:
      vx,nx=truth(x);vy,ny=truth(y)
      result=not vx or vy
    nodes=1+nx+ny
    assert nodes<=2*c.bit_length()+1
    return result,nodes

def enc(t,e):
    if isinstance(t,str):return int(t) if t.isdigit() else e[t]
    op,x,y=t
    return C(enc(x,e),enc(y,e))+(op=='E')

def eval_ast(t,e):
    if isinstance(t,str):return int(t) if t.isdigit() else e[t]
    op,x,y=t;x=eval_ast(x,e);y=eval_ast(y,e)
    return app(x,y) if op=='A' else (x==y if op=='E' else not x or y)

for c in range(65536):term(c);truth(c)
length_cases=0
for x in range(256):
 for y in range(256):
    z=C(x,y)
    if z:assert z.bit_length()>=x.bit_length()+y.bit_length()+1
    assert (z+1).bit_length()>=x.bit_length()+y.bit_length()+1
    for u in (0,x//2,x):
     for w in (0,y//2,y):assert app(u,w)<=z
    length_cases+=1

# Instance truth is checked through actual source numeric constructors,
# which distinguish formula-variable interpretation from term variables.
axiom_cases=0
for row,(name,t) in enumerate(AX):
    if name=='rho8':
      for bits in itertools.product((False,True),repeat=4):
        assert eval_ast(t,dict(zip(('a','b','c','u'),bits)))
    for z in range(20):
      e={'a':z,'b':(7*z+3)%32,'c':(11*z+9)%32,'u':(13*z+5)%32}
      f=enc(t,e)
      assert truth(f)[0],(name,e)
      axiom_cases+=1
assert truth(0)[0]
assert not truth(7)[0]
assert term(C(1,0))[0]==1

result={'status':'PASS_SMALL_OBSTRUCTION_CHECKS','axioms_sha256':hashlib.sha256(AXPATH.read_bytes()).hexdigest(),
 'axioms':len(AX),'universal_polynomial_nonnegative_certificates':{name:{str(m):c for m,c in p.items()} for name,p in polys.items()},
 'bounded_codes_checked':65536,'bounded_pair_cases':length_cases,'actual_numeric_axiom_instances':axiom_cases,
 'target7_false':True,'initial0_true':True,'literal_TM_nonhalting_proved':False,
 'B_formal_certificate':False,'scope':'Polynomial identities universal; tree/node/axiom executable checks bounded. Mathematical B-formalizability argument is in ground-valuation-obstruction.txt.'}
(BASE/'ground-valuation-check.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({k:v for k,v in result.items() if k!='universal_polynomial_nonnegative_certificates'}))
