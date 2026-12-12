"""Independent PRA172 formula-word and proof-selector check.

Uses explicit numerical evaluation of the stack interpreter, and recovery
of formula spines from their residues. Does not import the emitter or its
checker. Run with python -B audit172.py [PATH-TO-TABLE].
"""
from pathlib import Path
from math import isqrt
from hashlib import sha256
from itertools import product
import json, sys

assert __debug__
path = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).resolve().parent
assert sha256((path/'machine.tm').read_bytes()).hexdigest() == '53fd144b24f4340eb4ecd2c4dc15d50e178b8a293475b217ca3041a084cc5c41'
data = json.loads((path/'plan.json').read_text())
word, plan = data['word'], data['layout']
assert word[:6] == 'RXAXDC' and word[-2:] == 'GF'
assert plan['order']==[10,6,0,7,3,9,8,2,11,5,4,1]
def K(x,y):
    return (x+y)*(x+y+1)//2+y
def unK(q):
    t = (isqrt(8*q+1)-1)//2
    y = q-t*(t+1)//2
    return t-y,y
def I(x,y): return 3+3*K(y,x)
def C(x,y): return I(y,x)+2
def J(x,y): return I(x,y)+4
def E(x,y): return I(x,y)+2
def spine(q):
    seen=[]
    while q%3==0:
        assert q>=3
        q,a=unK((q-3)//3)
        assert a>=5 and a%3==2
        seen.append(a)
    assert q>=5 and q%3==2
    seen.append(q)
    return tuple(tuple(reversed(unK((a-5)//3))) for a in seen)
def raw(h,d,a,x=0):
    stack=[-1]
    fields=iter((d-x,x));d=0
    for b in word[1:-2]:
        if b=='X': d+=next(fields)
        elif b in 'DHAP': stack.append(dict(H=h,D=d,A=a,P=0)[b])
        elif b=='i': stack[-1]+=1
        else:
            assert b=='C'
            y=stack.pop()
            stack[-1]=I(stack[-1],y)
    assert stack[0]==-1 and len(stack)==13
    return stack[1:]
Z,L,S,R=0,2,4,1
B,U=I(Z,I(L,R)),I(C(S,L),R)
F,V=E(L,S),I(E(L,S),1)
assert F==74 and V==8775
def validate(h,d,a):
    rows=raw(h,d,a)
    assert rows[8]==V and rows[-1]==E(Z,C(Z,h))
    assert raw(h,d,a,d)==raw(h,d,a,d//2)==rows
    for q,k in zip(rows,plan['order']):
        if k==11: continue
        u,v,w=[(d,h,a),(d,a,h),(h,d,a),(h,a,d),(a,d,h),(a,h,d)][plan['prm'][k]]
        got=list(spine(q))
        orientation=plan['ori'][k]
        if orientation&8: got[0],got[1]=got[1],got[0]
        for i in range(len(got)):
            if orientation>>i&1: got[i]=got[i][::-1]
        expect=[
          [(C(C(u,v),w),C(u,C(v,w)))],
          [(C(Z,u),Z)],
          [(C(L,I(u,v)),u)],
          [(C(R,I(u,v)),v)],
          [(C(J(u,v),B),u)],
          [(C(J(u,v),U),C(v,J(u,v)))],
          [(w,u),(w,v),(u,v)],
          [(u,v),(C(u,w),C(v,w))],
          [(u,v),(C(w,u),C(w,v))],
          [(C(L,u),v),(C(R,u),w),(u,I(v,w))],
          [(C(u,B),v),(C(u,U),C(w,u)),(u,J(v,w))],
        ][k]
        assert got==expect,(k,got,expect)

def selectors(h,d,a):
    T=H=D=0
    base=[2901,4027,7901]
    stack=base.copy()
    def AX(c,x,y=0):
        nonlocal T,H,D
        p=H+D
        D=x+y
        vals=raw(p,D,c,x)
        stack.append(T)
        stack.extend(vals[:-1])
        H=0
        T=vals[-1] if p!=c else 0
    def shift(k):
        nonlocal T,H
        for _ in range(k):
            assert T+H!=1
            T,H=H,stack.pop()
    def mp(z):
        nonlocal T,H,D
        D+=z
        if I(T,D)==H:
            T=D
            stack.append(0)
        else: T=0
        H=0
    def P():
        AX(0,0);shift(11);mp(0)
    def restore(n):
        for _ in range(n):
            P(); shift(2)
    for j,row in enumerate(raw(h,d,a)[:-1][::-1],1):
        T=H=D=0
        P(); mp(h); AX(a,d)
        shift(j+1);restore(12-j)
        assert (T,H,D,stack)==(row,0,0,base)
    T=H=D=0
    P();mp(h);AX(h+1,0);restore(13)
    assert (T,H,D,stack)==(E(Z,C(Z,h)),0,0,base)
    T=H=D=0
    P();mp(0);AX(0,0);shift(4);restore(9)
    assert (T,H,D,stack)==(V,0,0,base)
    for x,y in [(E(h,d),E(a,h)),(E(d,d),I(E(a,h),E(h,d)))]:
        T=I(x,y);P();T=x;restore(1);mp(y);restore(1)
        assert (T,H,D,stack)==(y,0,0,base)

# The protected bottom after startup must not count as an equation proof.
T,H,W=3,0,9
for _ in range(2):
    assert T+H!=1
    T=H
    H,W=unK(W)
assert (T,H,W)==(0,2,0)
for e in (2,3,73,8774):
    # Let an earlier top be arbitrary. Renewal discards it before the first push.
    T,H,A,W=e+1,0,e,0
    assert A>=2
    first=K(T,W)
    assert first>0 and unK(first)==(e+1,0)
    vals=raw(H,0,A-2)
    frames=[(e+1,'protected')]+[(q,'bridge' if i==8 else 'equation-or-rule') for i,q in enumerate(vals[:-1])]
    assert len(frames)==12 and frames[-3]==(V,'bridge')
    for _ in range(11):
        v,name=frames.pop()
        assert name!='protected'
    assert frames.pop()==(e+1,'protected') and not frames
    # A discovered raw F or V is now at the empty-stack renewal boundary.
    assert e+1>=3
for h,d,a in product([0,1,2,3,4,5,7,74,8775,123456],repeat=3):
    validate(h,d,a)
for h,d,a in product([0,1,19,74,8775],repeat=3):
    selectors(h,d,a)
def s(x): return K(0,x)
for u in [20,21,23,100,250,1000]:
    a=s(u)+2; b=K(a,0); N=s(b)
    assert s(s(s(2*u+2)))>=2*N
    assert N-2==K(2,K(1,K(0,u)))
    for k in range(1,10*u+1):
        assert N-k==K(k,b-k)
        assert b-k==K(k-1,a-k)
        x,r=unK(a-k)
        assert x+k-1<=11*u and r<=u
        if k==1: assert x==u+1 and r==0
        if r: assert s(N-2)+r==K(N-r,r-1)
print('OK: 1000 label assignments, 125 selectors and 6 renewal parameter samples')
