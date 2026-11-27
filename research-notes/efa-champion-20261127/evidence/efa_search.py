"""EFA-1: explicit finite-refutation checker and exhaustive proof-code search.

This is an executable mathematical source, NOT a compiled literal TM.
Classical first-order logic with equality; standard bounded induction in
0,S,+,*,binary exponentiation,<. Every proof node has a natural-number code.
All recursive calls are to smaller codes. No axiom oracle or native theorem
prover is used. Run --test or --search --limit N for bounded experiments.
"""
from functools import lru_cache
from math import isqrt
import argparse,json,hashlib
from pathlib import Path

Z=('0',); F=('false',)
V=lambda i:('v',i)
S=lambda a:('s',a)
Add=lambda a,b:('+',a,b)
Mul=lambda a,b:('*',a,b)
Pow=lambda a,b:('^',a,b)
Eq=lambda a,b:('=',a,b)
Lt=lambda a,b:('<',a,b)
Imp=lambda a,b:('imp',a,b)
All=lambda i,a:('all',i,a)
Not=lambda a:Imp(a,F)
And=lambda a,b:Not(Imp(a,Not(b)))
Iff=lambda a,b:And(Imp(a,b),Imp(b,a))
Ex=lambda i,a:Not(All(i,Not(a)))
BAll=lambda i,t,a:All(i,Imp(Lt(V(i),t),a))
BEx=lambda i,t,a:Not(BAll(i,t,Not(a)))

def pair(a,b):
    s=a+b;return s*(s+1)//2+b

def unpair(n):
    s=(isqrt(8*n+1)-1)//2;b=n-s*(s+1)//2;return s-b,b

def pack(*xs):
    if len(xs)==1:return xs[0]
    return pair(xs[0],pack(*xs[1:]))

def unpack(n,k):
    if k==1:return (n,)
    a,b=unpair(n);return (a,*unpack(b,k-1))

@lru_cache(maxsize=8192)
def term(n):
    if n==0:return Z
    tag,p=(n-1)%5,(n-1)//5
    if tag==0:return V(p)
    if tag==1:return S(term(p))
    a,b=unpair(p)
    return (Add,Mul,Pow)[tag-2](term(a),term(b))

def term_code(t):
    tag=t[0]
    if tag=='0':return 0
    if tag=='v':return 5*t[1]+1
    if tag=='s':return 5*term_code(t[1])+2
    return 5*pair(term_code(t[1]),term_code(t[2]))+{'+':3,'*':4,'^':5}[tag]

@lru_cache(maxsize=8192)
def formula(n):
    if n==0:return F
    tag,p=(n-1)%4,(n-1)//4
    a,b=unpair(p)
    if tag==0:return Eq(term(a),term(b))
    if tag==1:return Lt(term(a),term(b))
    if tag==2:return Imp(formula(a),formula(b))
    return All(a,formula(b))

def formula_code(f):
    tag=f[0]
    if tag=='false':return 0
    if tag in ('=','<'):return 4*pair(term_code(f[1]),term_code(f[2]))+{'=':1,'<':2}[tag]
    if tag=='imp':return 4*pair(formula_code(f[1]),formula_code(f[2]))+3
    return 4*pair(f[1],formula_code(f[2]))+4

def tfv(t):
    if t[0]=='0':return frozenset()
    if t[0]=='v':return frozenset([t[1]])
    if t[0]=='s':return tfv(t[1])
    return tfv(t[1])|tfv(t[2])

def fv(f):
    if f==F:return frozenset()
    if f[0] in ('=','<'):return tfv(f[1])|tfv(f[2])
    if f[0]=='imp':return fv(f[1])|fv(f[2])
    return fv(f[2])-{f[1]}

def tsub(t,x,u):
    if t[0]=='0':return t
    if t[0]=='v':return u if t[1]==x else t
    if t[0]=='s':return S(tsub(t[1],x,u))
    return (t[0],tsub(t[1],x,u),tsub(t[2],x,u))

def sub(f,x,t):
    """Partial free-for substitution. None means variable capture would occur."""
    if f==F:return F
    if f[0] in ('=','<'):return (f[0],tsub(f[1],x,t),tsub(f[2],x,t))
    if f[0]=='imp':
        a,b=sub(f[1],x,t),sub(f[2],x,t)
        return None if a is None or b is None else Imp(a,b)
    i,a=f[1:]
    if i==x or x not in fv(a):return f
    if i in tfv(t):return None
    b=sub(a,x,t)
    return None if b is None else All(i,b)

def bounded(f):
    """Delta0 grammar, with bounded existential encoded as not-forall-not."""
    if f==F or f[0] in ('=','<'):return True
    if f[0]=='imp':return bounded(f[1]) and bounded(f[2])
    i,b=f[1:]
    if b[0]!='imp':return False
    guard,body=b[1:]
    return guard[0]=='<' and guard[1]==V(i) and i not in tfv(guard[2]) and bounded(body)

x,y,z=V(0),V(1),V(2)
ARITH=(
    Not(Eq(S(x),Z)),
    Imp(Eq(S(x),S(y)),Eq(x,y)),
    Eq(Add(x,Z),x),
    Eq(Add(x,S(y)),S(Add(x,y))),
    Eq(Mul(x,Z),Z),
    Eq(Mul(x,S(y)),Add(Mul(x,y),x)),
    Eq(Pow(x,Z),S(Z)),
    Eq(Pow(x,S(y)),Mul(Pow(x,y),x)),
    Iff(Lt(x,y),Ex(2,Eq(Add(x,S(z)),y))),
)

def induction(i,a):
    if not bounded(a):return None
    base,step=sub(a,i,Z),sub(a,i,S(V(i)))
    assert base is not None and step is not None
    return Imp(base,Imp(All(i,Imp(a,step)),All(i,a)))

# Proof tags: arithmetic, induction, K, S, DNE, UI, QMove,
# equality reflexivity, Leibniz substitution, MP, closed GEN.
@lru_cache(maxsize=32768)
def proof(n):
    tag,p=n%11,n//11
    if tag==0:return ARITH[p] if p<len(ARITH) else None
    if tag==1:
        i,a=unpair(p);return induction(i,formula(a))
    if tag==2:
        a,b=map(formula,unpair(p));return Imp(a,Imp(b,a))
    if tag==3:
        a,b,c=map(formula,unpack(p,3));return Imp(Imp(a,Imp(b,c)),Imp(Imp(a,b),Imp(a,c)))
    if tag==4:
        a=formula(p);return Imp(Not(Not(a)),a)
    if tag==5:
        i,a,t=unpack(p,3);a=formula(a);b=sub(a,i,term(t))
        return None if b is None else Imp(All(i,a),b)
    if tag==6:
        i,a,b=unpack(p,3);a,b=formula(a),formula(b)
        return None if i in fv(a) else Imp(All(i,Imp(a,b)),Imp(a,All(i,b)))
    if tag==7:
        t=term(p);return Eq(t,t)
    if tag==8:
        i,a,t,u=unpack(p,4);a=formula(a);t,u=term(t),term(u)
        at,au=sub(a,i,t),sub(a,i,u)
        return None if at is None or au is None else Imp(Eq(t,u),Imp(at,au))
    if tag==9:
        major,minor=unpair(p)
        assert major<n and minor<n
        m,a=proof(major),proof(minor)
        return m[2] if m is not None and m[0]=='imp' and a is not None and m[1]==a else None
    i,h=unpair(p);assert h<n
    a=proof(h);return None if a is None else All(i,a)

def pc(tag,*args):return 11*pack(*args)+tag

def search(limit=None,target=F):
    n=0
    while limit is None or n<limit:
        if proof(n)==target:return n
        n+=1
    return None

def tests():
    for n in range(512):
        assert pair(*unpair(n))==n
        assert term_code(term(n))==n
        assert formula_code(formula(n))==n
    good=BAll(1,V(0),Eq(V(1),V(1)))
    assert bounded(good) and bounded(BEx(1,V(0),Eq(V(1),Z)))
    assert not bounded(All(1,Eq(V(1),V(1))))
    assert not bounded(BAll(1,S(V(1)),Eq(V(1),Z)))
    assert induction(0,good) is not None
    assert induction(0,All(1,Eq(V(1),V(1)))) is None
    capt=All(1,Lt(V(0),V(1)))
    assert sub(capt,0,V(1)) is None
    assert proof(pc(5,0,formula_code(capt),term_code(V(1)))) is None
    # A valid generalization + instantiation of S(x) != 0.
    arith=pc(0,0); gen=pc(10,0,arith)
    ui=pc(5,0,formula_code(ARITH[0]),term_code(Z))
    inst=pc(9,ui,gen)
    assert proof(inst)==Not(Eq(S(Z),Z))
    assert proof(pc(9,ui,pc(7,0))) is None  # mismatched premise
    assert proof(pc(0,9)) is None          # no tenth arithmetic oracle axiom
    refl=pc(7,term_code(Z));assert proof(refl)==Eq(Z,Z)
    assert search(100,Eq(Z,Z))==refl
    assert search(4096,F) is None
    valid=sum(proof(i) is not None for i in range(4096))
    result={'status':'PASS_BOUNDED_EFA_SOURCE_CHECKS','theory':'EFA-1','arithmetic_axioms':len(ARITH),'proof_tags':11,'roundtrip_codes':512,'searched_proof_codes':4096,'valid_proofs_in_prefix':valid,'falsity_found':False,'instantiation_proof_code_bits':inst.bit_length(),'capture_and_nonbounded_induction_rejected':True,'scope':'Executable proof-search source and bounded regression checks; no literal TM or full correctness formalization yet.'}
    Path(__file__).with_name('source-check.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result))

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--test',action='store_true');p.add_argument('--search',action='store_true');p.add_argument('--limit',type=int);a=p.parse_args()
    if a.test:tests()
    elif a.search:
        hit=search(a.limit)
        print(json.dumps({'result':'refutation' if hit is not None else 'bounded-inconclusive','proof_code':hit,'limit':a.limit}))
    else:p.print_help()
