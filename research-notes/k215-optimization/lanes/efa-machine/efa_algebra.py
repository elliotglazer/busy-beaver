"""Candidate ground conditional-equational presentation of EFA.

Adapted from the sibling PRA lane's finite function algebra. Its full reverse
interpretation into standard EFA is a remaining proof obligation. This checker
is exact for the displayed algebra; it is NOT a literal Turing machine.
"""
from math import isqrt
from pathlib import Path
import argparse, hashlib, json


def pair(a,b):
    s=a+b
    return s*(s+1)//2+b


def unpair(n):
    s=(isqrt(8*n+1)-1)//2
    b=n-s*(s+1)//2
    return s-b,b


def seq(xs):
    def gamma(n):
        word=bin(n+1)[2:]
        return '0'*(len(word)-1)+word
    return int('1'+gamma(len(xs))+''.join(gamma(x) for x in xs),2)


def unseq(n):
    if not isinstance(n,int) or n<2:return None
    word=bin(n)[3:];pos=0
    def take():
        nonlocal pos
        start=pos
        while pos<len(word) and word[pos]=='0':pos+=1
        width=pos-start+1
        if pos+width>len(word):return None
        out=int(word[pos:pos+width],2)-1;pos+=width
        return out
    length=take()
    if length is None or length>len(word)-pos:return None
    out=[]
    for _ in range(length):
        x=take()
        if x is None:return None
        out.append(x)
    return out if pos==len(word) else None


# Unused atomic codes 1 mod 4 may denote zero. Code0 is the zero function;
# C(0,0)=0 is compatible with composition, not an arbitrary syntax collision.
Z,S,L,R,ADD,MUL,EXP,MIN=0,1,5,9,13,17,21,25
C=lambda f,g:4*pair(f,g)
BR=lambda f,k:4*pair(f,k)+2
P=lambda f,g:4*pair(f,g)+3
OPS=(C,BR,P)
I=P(L,R)
B=P(Z,I)
T=P(C(S,L),R)
D=lambda f:P(L,P(f,R))

def STEP(f,k):
    # First component of k supplies the recursive step, on (n,(v,x));
    # second supplies the bound, on (n,x), independent of recursive value v.
    return C(MIN,P(C(C(L,k),D(f)),C(R,k)))

TARGET=(Z,C(S,Z))


def axiom(tag,f,g,h):
    if tag==0:return C(C(f,g),h),C(f,C(g,h))
    if tag==1:return C(f,I),f
    if tag==2:return C(Z,f),Z
    if tag==3:return C(L,P(f,g)),f
    if tag==4:return C(R,P(f,g)),g
    if tag==5:return P(C(L,f),C(R,f)),f
    if tag==6:return C(BR(f,g),B),f
    if tag==7:return C(BR(f,g),T),STEP(BR(f,g),g)
    if tag==8:return C(ADD,P(I,Z)),I
    if tag==9:return C(ADD,P(L,C(S,R))),C(S,ADD)
    if tag==10:return C(MUL,P(I,Z)),Z
    if tag==11:return C(MUL,P(L,C(S,R))),C(ADD,P(MUL,L))
    if tag==12:return C(EXP,P(I,Z)),C(S,Z)
    if tag==13:return C(EXP,P(L,C(S,R))),C(MUL,P(EXP,L))
    if tag==14:return C(MIN,P(Z,I)),Z
    if tag==15:return C(MIN,P(I,Z)),Z
    if tag==16:return C(MIN,P(C(S,L),C(S,R))),C(S,MIN)
    return None


def check_steps(steps):
    out=[]
    for ins in steps:
        if not ins or any(not isinstance(x,int) or x<0 for x in ins):return None
        tag=ins[0];eq=None
        def prior(i):return out[i] if i<len(out) else None
        if tag==0 and len(ins)==2:eq=ins[1],ins[1]
        elif tag==1 and len(ins)==5:eq=axiom(*ins[1:])
        elif tag==2 and len(ins)==2:
            a=prior(ins[1])
            if a is not None:eq=a[1],a[0]
        elif tag==3 and len(ins)==3:
            a,b=prior(ins[1]),prior(ins[2])
            if a is not None and b is not None and a[1]==b[0]:eq=a[0],b[1]
        elif tag==4 and len(ins)==4 and ins[1]<3:
            a,b=prior(ins[2]),prior(ins[3])
            if a is not None and b is not None:
                op=OPS[ins[1]];eq=op(a[0],b[0]),op(a[1],b[1])
        elif tag==5 and len(ins)==6:
            i,j,f,g,k=ins[1:]
            if prior(i)==(C(f,B),g) and prior(j)==(C(f,T),STEP(f,k)):
                eq=f,BR(g,k)
        if eq is None:return None
        out.append(eq)
    return out[-1] if out else None


def check_code(n):
    raw=unseq(n)
    if raw is None:return None
    rows=[]
    for code in raw:
        row=unseq(code)
        if row is None:return None
        rows.append(row)
    return check_steps(rows)


def search(limit=None):
    n=0
    while limit is None or n<limit:
        if check_code(n)==TARGET:return n
        n+=1
    return None


class Proof:
    def __init__(self):self.steps=[];self.eqs=[]
    def put(self,row):
        self.steps.append(row);eq=check_steps(self.steps)
        assert eq is not None,row
        self.eqs.append(eq);return len(self.steps)-1
    def refl(self,a):return self.put([0,a])
    def ax(self,n,f=Z,g=Z,h=Z):return self.put([1,n,f,g,h])
    def sym(self,i):return self.put([2,i])
    def trans(self,i,j):return self.put([3,i,j])
    def cong(self,op,i,j):return self.put([4,op,i,j])
    def unique(self,i,j,f,g,k):return self.put([5,i,j,f,g,k])
    def distro(self,f,g,h):
        q=C(P(f,g),h)
        l=self.trans(self.sym(self.ax(0,L,P(f,g),h)),self.cong(0,self.ax(3,f,g),self.refl(h)))
        r=self.trans(self.sym(self.ax(0,R,P(f,g),h)),self.cong(0,self.ax(4,f,g),self.refl(h)))
        return self.trans(self.sym(self.ax(5,q)),self.cong(2,l,r))
    def left_id(self,f):return self.trans(self.distro(L,R,f),self.ax(5,f))


def syntax_metrics():
    # Structural source expressions; not a register or physical-state count.
    c=lambda a,b:('C',a,b);p=lambda a,b:('P',a,b)
    br=lambda a,b:('BR',a,b)
    z,s,l,r,a,m,e,n,f,g,h='Z S L R ADD MUL EXP MIN f g h'.split()
    i=p(l,r);base=p(z,i);step=p(c(s,l),r)
    d=lambda x:p(l,p(x,r))
    rhs=lambda x,k:c(n,p(c(c(l,k),d(x)),c(r,k)))
    axes=[(c(c(f,g),h),c(f,c(g,h))),(c(f,i),f),(c(z,f),z),
          (c(l,p(f,g)),f),(c(r,p(f,g)),g),(p(c(l,f),c(r,f)),f),
          (c(br(f,g),base),f),(c(br(f,g),step),rhs(br(f,g),g)),
          (c(a,p(i,z)),i),(c(a,p(l,c(s,r))),c(s,a)),
          (c(m,p(i,z)),z),(c(m,p(l,c(s,r))),c(a,p(m,l))),
          (c(e,p(i,z)),c(s,z)),(c(e,p(l,c(s,r))),c(m,p(e,l))),
          (c(n,p(z,i)),z),(c(n,p(i,z)),z),
          (c(n,p(c(s,l),c(s,r))),c(s,n))]
    rules=[(c(f,base),g),(c(f,step),rhs(f,h)),(f,br(g,h))]
    seen=set()
    def visit(t):
        seen.add(t)
        return 1 if isinstance(t,str) else 1+sum(visit(a) for a in t[1:])
    expanded=sum(visit(x) for eq in axes+rules for x in eq)
    return {'expanded_nodes':expanded,'shared_nodes':len(seen),
            'compound_shared_nodes':sum(isinstance(x,tuple) for x in seen)}


def tests():
    p=Proof();k=P(Z,Z)
    # Prove STEP(Z,k)=0 from projection and min(a,0)=0.
    left=p.trans(p.cong(0,p.ax(3,Z,Z),p.refl(D(Z))),p.ax(2,D(Z)))
    right=p.ax(4,Z,Z)
    inner=p.cong(2,left,right)
    first=p.cong(0,p.refl(MIN),inner)
    # MIN(P(I,Z)) o Z = 0. Normalize the argument using cartesian laws.
    lhs=p.trans(p.cong(0,p.ax(15),p.refl(Z)),p.ax(2,Z))
    dz=p.distro(I,Z,Z)
    dz=p.trans(dz,p.cong(2,p.left_id(Z),p.ax(2,Z)))
    normalized=p.trans(p.ax(0,MIN,P(I,Z),Z),p.cong(0,p.refl(MIN),dz))
    minzero=p.trans(p.sym(normalized),lhs)
    second=p.trans(first,minzero)
    assert p.eqs[second]==(STEP(Z,k),Z)
    step=p.trans(p.ax(2,T),p.sym(second))
    base=p.ax(2,B)
    last=p.unique(base,step,Z,Z,k)
    assert p.eqs[last]==(Z,BR(Z,k))
    encoded=seq([seq(s) for s in p.steps])
    assert check_code(encoded)==p.eqs[-1]
    bad=[r[:] for r in p.steps];bad[last][2]=base
    assert check_steps(bad) is None
    bad=[r[:] for r in p.steps];bad[last][-1]=P(S,Z)
    assert check_steps(bad) is None
    assert check_steps([[1,17,0,0,0]]) is None
    assert search(20000) is None
    # Check the exact boolean argument used to recover induction via uniqueness.
    for a in (0,1):
        for b in (0,1):
            assert (a<=b)==((1-b)==min((1-a)*(1-b),1))
    result={'status':'PASS_CANDIDATE_ALGEBRA_CHECKS','axioms':17,'constants':8,
      'binary_operators':3,'proof_tags':6,'induction_premises':2,
      'bounded_recursion_example_steps':len(p.steps),'example_code_bits':encoded.bit_length(),
      'negative_controls':3,'bounded_search_codes':20000,'source_syntax_metrics':syntax_metrics(),
      'standard_EFA_forward_soundness':'ordinary proof recipe; not kernel checked',
      'standard_EFA_reverse_interpretation':'OPEN: full algebraic translation',
      'literal_binary_tm':False,'state_count':None,
      'source_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
    Path(__file__).with_suffix('.test.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result))


if __name__=='__main__':
    parser=argparse.ArgumentParser();parser.add_argument('--test',action='store_true')
    parser.add_argument('--search-limit',type=int);args=parser.parse_args()
    if args.test:tests()
    if args.search_limit is not None:print(search(args.search_limit))
