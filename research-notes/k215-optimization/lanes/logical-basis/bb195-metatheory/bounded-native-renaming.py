"""Small diagnostics for the exact positive-variable Q221 formula codec.
No external proof file is modified. This is not an arithmetic certificate.
"""
import hashlib
import json
from datetime import datetime, timezone
from pathlib import Path
from math import isqrt

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
F = ('F',)

def pair(a, b):
    return (a+b)*(a+b+1)//2+b

def unpair(n):
    s = (isqrt(8*n+1)-1)//2
    b = n-s*(s+1)//2
    return s-b, b

def enc(f):
    k = f[0]
    if k == 'F': return 1
    if k == 'I': return 4*pair(enc(f[1]),enc(f[2]))
    if k == 'Q': return 4*pair(enc(f[2]),f[1])+2
    return 4*pair(f[1],f[2])+{'R':1,'E':3}[k]

def size(f):
    if f[0] == 'I': return 1+size(f[1])+size(f[2])
    if f[0] == 'Q': return 1+size(f[2])
    return 1

def renamed(f,x,y):
    r = lambda z: y if z == x else z
    k = f[0]
    if k == 'F': return f
    if k == 'I': return (k,renamed(f[1],x,y),renamed(f[2],x,y))
    if k == 'Q':
        assert f[1] != x and f[1] != y
        return (k,f[1],renamed(f[2],x,y))
    return (k,r(f[1]),r(f[2]))

def numeric(c,x,y):
    assert c > 0
    if c == 1: return 1
    a,b = unpair(c//4)
    t = c%4
    if t == 0:
        assert a > 0 and b > 0
        return 4*pair(numeric(a,x,y),numeric(b,x,y))
    if t == 2:
        assert a > 0 and b > 0 and b != x and b != y
        return 4*pair(numeric(a,x,y),b)+2
    assert a > 0 and b > 0
    a = y if a == x else a
    b = y if b == x else b
    return 4*pair(a,b)+t

# Polynomial p(t) used in the bound, represented by coefficient lists.
def add(a,b):
    out=[0]*max(len(a),len(b))
    for i,v in enumerate(a): out[i]+=v
    for i,v in enumerate(b): out[i]+=v
    return out

def scale(a,n): return [v*n for v in a]

def mul(a,b):
    out=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): out[i+j]+=x*y
    return out

def constructor(a,b,t):
    s=add(a,b)
    return add(add(scale(mul(s,s),2),scale(s,2)),add(scale(b,4),[t]))

def poly(f,x):
    lab=lambda n: [0,1] if n==x else [n]
    k=f[0]
    if k=='F': return [1]
    if k=='I': return constructor(poly(f[1],x),poly(f[2],x),0)
    if k=='Q': return constructor(poly(f[2],x),[f[1]],2)
    return constructor(lab(f[1]),lab(f[2]),{'R':1,'E':3}[k])

forms=[F,('R',1,1),('R',1,2),('R',2,3),('E',1,2)]
for _ in range(3):
    old=forms[-20:]
    forms += [('Q',9,f) for f in old]
    forms += [('I',f,old[(j+3)%len(old)]) for j,f in enumerate(old)]
checks=0
for f in forms:
    c=enc(f)
    assert size(f)<=c.bit_length()
    p=poly(f,1)
    while len(p)>1 and p[-1]==0:p.pop()
    d=len(p)-1
    assert sum(p)<=c
    if d: assert p[-1]>=2**(d-1) and d<=c.bit_length()
    for y in (1,2,3,5,17):
        out=numeric(c,1,y)
        assert out==enc(renamed(f,1,y))
        assert out==sum(v*y**i for i,v in enumerate(p))
        b=max(2,c,y);m=b.bit_length()
        assert out<=b**(m+1)
        assert out.bit_length()<=2*m*m
        k=16*m*(16*m+1)
        assert 256*m**4<=k*(k+1)
        checks+=1
bad=0
for c,x,y in [(enc(('Q',1,('R',1,2))),1,3),(enc(('Q',3,('R',1,2))),1,3),(4*pair(0,1),1,3)]:
    try:numeric(c,x,y)
    except AssertionError:bad+=1
assert bad==3
out={'utc':datetime.now(timezone.utc).isoformat(), 'status':'BOUNDED_DIAGNOSTICS_PASS', 'formulas':len(forms),'renaming_cases':checks,'negative_controls':bad,'max_input_bits':max(enc(f).bit_length() for f in forms),'script_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'scope':'Exact numerical identity and displayed inequalities on small syntax. Not a T proof or a machine certificate.'}
(HERE/'bounded-native-renaming-check.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf-8')
print(json.dumps(out))