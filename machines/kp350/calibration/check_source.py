"""Check the literal, the two numerical stack words, and all fourteen gate projections."""
from pathlib import Path
from hashlib import sha256
import json

here=Path(__file__).resolve().parent
def I(x,y):return ["I",x,y]
def Mem(x,y):return ["M",x,y]
def All(x,a):return ["Q",a,x]
def L(x,y):return ["E",x,y]
def Eq(x,y):return L(x,I(1,y))
def B(a):return L(a,1)
def N(a):return I(a,1)
def And(a,b):return N(I(a,N(b)))
def Ex(v,a):return N(All(v,N(a)))
def Bi(a,b):return And(I(a,b),I(b,a))
def In(v,s,a):return All(v,I(Mem(v,s),a))

a,h,d="A","H","D"
u=["+",a,4]
total=In(1,3,N(All(2,a)))
cover=In(1,3,N(In(2,u,a)))
back=In(2,u,N(In(1,3,a)))
columns=[
    I(Eq(h,d),All(a,Eq(h,d))),I(Mem(h,d),All(a,Mem(h,d))),
    I(Eq(h,d),Eq(d,h)),Eq(h,h),I(Eq(h,d),I(Eq(h,a),Eq(d,a))),
    B(Mem(h,d)),B(Eq(h,d)),I(B(h),I(B(d),B(I(h,d)))),
    I(B(a),B(In(h,d,a))),I(All(3,Bi(Mem(3,1),Mem(3,2))),Eq(1,2)),
    Ex(3,All(1,N(In(2,3,N(I(Mem(1,3),Mem(1,2))))))),
    Ex(3,In(1,2,In(2,1,Mem(2,3)))),
    I(B(a),I(total,N(All(u,I(cover,N(back)))))),
    I(All(1,I(In(u,1,All(1,I(Eq(1,u),a))),a)),All(1,a))]
def four(e):
    return [I(Mem(h,d),I(e(h,a),Mem(a,d))),I(e(h,d),I(Mem(a,h),Mem(a,d))),
            Ex(d,e(h,d)),I(All(d,a),I(All(d,I(a,h)),All(d,h)))]
def stack(t):
    if isinstance(t,int):return ["push"]+["incT"]*t
    if isinstance(t,str):return ["push","copy"+t]
    k,x,y=t
    if k=="+":return stack(x)+["incT"]*y
    return stack(x)+stack(y)+["cons"]+["incT"]*{"I":0,"M":1,"Q":2,"E":3}[k]

if __name__=="__main__":
    frozen=(here/"gate.json").read_bytes()
    assert sha256(frozen).hexdigest()=="059fbb7d7a2f0cd6dc2e72f5bd242eb624af61a4877f08936204142e0be2f3dd"
    record=json.loads(frozen)
    core=1
    for c in reversed(columns):core=I(c,core)
    assert columns==record["clauses"] and N(core)==record["gate"]
    assert stack(N(core))==record["word"] and len(record["word"])==573
    assert sum(len(stack(t)) for t in four(L))==89
    assert sum(len(stack(t)) for t in four(Eq))==98
    literal=(here/"kp350.tm").read_bytes()
    assert sha256(literal).hexdigest()=="c556dd77c88f99e1a28b834ca1973fbf7ab15da861036cdc965c6b36ba13dd04"
    # Text format name of HALT is the index immediately after the working states.
    rows=[s.split() for s in literal.decode().splitlines()]
    assert len(rows)==700
    assert {(int(q),int(b)) for q,b,w,dr,dst in rows}=={(q,b) for q in range(350) for b in (0,1)}
    assert all(int(w) in (0,1) and dr in ("R","L") and 0<=int(dst)<=350 for q,b,w,dr,dst in rows)
    assert any(int(dst)==350 for q,b,w,dr,dst in rows)
    print("KP350 literal SHA, 700 arms, 14 axiom projections, 573 gate operations, 98 replacement head operations passed")

