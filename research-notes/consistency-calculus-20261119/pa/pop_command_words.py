"""Finite arithmetic spot checks of new proof-word macros, not universal proofs."""
from pathlib import Path
import json,itertools
ROOT=Path(__file__).resolve().parent
pair=lambda a,b:(a+b)*(a+b+1)//2+b
I=lambda a,b:4*pair(a,b)
M=lambda a,b:I(a,b)+1
E=lambda a,b:I(a,b)+3
U=lambda a,b:I(b,a)+2
N=lambda a:I(a,1)
ex=lambda a,b:N(U(a,N(b)))
conj=lambda a,b:N(I(a,N(b)))
def gate(a,b,c):
    if c in(a,b):return 0
    P=I(c,M(c,b));sep=U(b,conj(I(M(a,b),P),I(M(c,b),c)))
    return N(I(I(E(a,b),U(c,E(a,b))),I(I(M(a,b),U(c,M(a,b))),U(c,I(sep,N(P))))))
def heads(D,H,A,d,h):
    return [I(U(D,A),I(U(D,I(A,H)),U(D,H))),ex(D,E(H,D)),
            I(E(H,D),I(M(A,H),M(A,D))),I(M(H,D),I(E(H,A),M(A,D))),
            I(U(D,U(A,H)),U(A,U(D,H))),I(ex(D,U(D,H)),H),
            I(I(I(H,d),D),I(I(D,H),I(A,H))),U(d,h)]
S=('s',)
AX=lambda c=0,x=0,y=0:('a',c,x,y)
MP=lambda x=0:('m',x)
C=[AX()]+[S]*7+[MP()]
RESET=C+C
PUSH=[AX()]+[S]*6+[MP()]+C
POP=[AX()]+[S]*9
def canon(w):
    w=list(w)
    while w and w[-1]==0:w.pop()
    return w
def state(t,w,d,h):return t,canon(w),d,h
def step(s,c):
    t,w,d,h=s;w=list(w)
    if c[0]=='s':
        if t+h==1:return None
        return state(h,w[1:],d,w[0]if w else 0)
    if c[0]=='m':
        v=d+c[1]
        if I(t,v)==h:t,w=v,[0]+w
        else:t=0
        return state(t,w[1:],v,w[0]if w else 0)
    _,a,x,y=c;D,H=d+x,h+y;hs=heads(D,H,a,d,h)
    return state(gate(H,D,a),hs[1:]+[t]+w,0,hs[0])
def run(s,cs):
    for c in cs:
        if s is None:return None
        s=step(s,c)
    return s
def offset(u):return []if u==0 else PUSH+[MP(u)]
def main():
    checked=0
    assert heads(0,0,0,0,0)[5]==56127362135544
    assert heads(0,0,0,0,0)[6]==0
    assert U(0,0)==2
    checked+=3
    for t,d,h in itertools.product(range(4),repeat=3):
        for w in([], [8,9]):
            s=state(t,w,d,h)
            assert run(s,C)==state(0,w,0,t);checked+=1
            assert run(s,RESET)==state(0,w,0,0);checked+=1
            assert run(s,POP)==state(t,w[1:],0,w[0]if w else 0);checked+=1
    for t in range(5):
        for w in([], [8,9]):
            s=state(t,w,0,0)
            assert run(s,PUSH)==state(0,[t]+w,0,0);checked+=1
            for u in range(4):
                assert run(state(0,w,0,0),offset(u))==state(0,w,u,0);checked+=1
                gen=PUSH+offset(u)+[S,AX(u)]+[S]*8
                assert run(s,gen)==state(U(u,t),w,0,0);checked+=1
    for D,H,A in itertools.product(range(3),repeat=3):
        w=[8,9];hs=heads(D,H,A,0,0)
        for j in range(1,7):
            cs=RESET+[AX(A,D,H)]+[S]*j+POP*(8-j)
            assert run(state(4,w,0,0),cs)==state(hs[j-1],w,0,0);checked+=1
        cs=RESET+[AX(A,D,H)]+POP*8
        assert run(state(4,w,0,0),cs)==state(gate(H,D,A),w,0,0);checked+=1
    for a,b in itertools.product(range(4),repeat=2):
        w=[8,9];start=state(0,[a,I(a,b),0]+w,0,0)
        suffix=[S,S,MP(b)]+POP
        assert run(start,suffix)==(None if a==1 else state(b,w,0,0));checked+=1
    for a,b,c in itertools.product(range(4),repeat=3):
        for u in range(a+1):
            w=[8,9]
            cs=RESET+offset(u)+[AX(b,a-u,c)]+[S]*7+POP
            rho=I(I(I(c,u),a),I(I(a,c),I(b,c)))
            assert run(state(4,w,2,3),cs)==state(rho,w,0,0);checked+=1
    out={'status':'FINITE_ARITHMETIC_SPOT_CHECKS_PASS_NOT_UNIVERSAL_PROOF','cases':checked,
         'macros':{'C':C,'reset':RESET,'push_normalized':PUSH,'pop':POP},
         'source_semantics_binding':'Return CB1 goes to 3810. With H and scratch zero, guard_zero followed by stack decode preserves T and pops W into H.',
         'literal_status':'The modified 196-state table passes 4959 symbolic primitive cases but halts from blank tape at step 42845. It is rejected until startup is fixed.'}
    (ROOT/'pop-command-word-checks.json').write_text(json.dumps(out,indent=2)+'\n');print(json.dumps({'status':out['status'],'cases':checked}))
if __name__=='__main__':main()
