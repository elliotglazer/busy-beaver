"""Small exact prototype of the locally nameless epsilon critical generator.
No TM, Lean proof, or state-count claim. Every raw integer has a term/formula
parse, but escaping bound indices reject a critical instance.
"""
from math import isqrt
from functools import lru_cache
import random,json
from pathlib import Path

def P(a,b): return (a+b)*(a+b+1)//2+b
def unpair(n):
    w=(isqrt(8*n+1)-1)//2;b=n-w*(w+1)//2
    return w-b,b

def I(a,b):return 2*P(a,b)
def E(a,b):return 2*P(a,b)+3
def B(a,b):return 2*P(a,b)+2
def V(i):return 4*i+1
def Bound(i):return 8*i+7
def EPS(a):return 8*a+3

@lru_cache(None)
def scoped(n,mode,d):
    if mode=='f':
        if n in(0,1):return True
        a,b=unpair(n//2 if n%2==0 else (n-3)//2)
        m='f'if n%2==0 else't'
        return scoped(a,m,d)and scoped(b,m,d)
    if n==0:return True
    if n%2==0:
        a,b=unpair((n-2)//2);return scoped(a,'t',d)and scoped(b,'t',d)
    if n%4==1:return True
    if n%8==3:return scoped((n-3)//8,'f',d+1)
    return (n-7)//8<d

class Escape(ValueError):pass

def instantiate(n,t,mode='f',d=0):
    """Remove exactly one ambient binder; t must be locally closed."""
    if mode=='f':
        if n in(0,1):return n
        if n%2==0:
            a,b=unpair(n//2);return I(instantiate(a,t,'f',d),instantiate(b,t,'f',d))
        a,b=unpair((n-3)//2);return E(instantiate(a,t,'t',d),instantiate(b,t,'t',d))
    if n==0 or n%4==1:return n
    if n%2==0:
        a,b=unpair((n-2)//2);return B(instantiate(a,t,'t',d),instantiate(b,t,'t',d))
    if n%8==3:return EPS(instantiate((n-3)//8,t,'f',d+1))
    k=(n-7)//8
    if k<d:return n
    if k==d:return t
    raise Escape((k,d))

def critical(a,t):
    if not scoped(t,'t',0):return 0
    try:return I(instantiate(a,t),instantiate(a,EPS(a)))
    except Escape:return 0

# Independent AST representation/opening, used as a differential check.
def decode(n,m):
    if m=='f':
        if n==0:return ('T',)
        if n==1:return ('F',)
        a,b=unpair(n//2 if n%2==0 else(n-3)//2);tag='I'if n%2==0 else'E';mm='f'if tag=='I'else't'
        return(tag,decode(a,mm),decode(b,mm))
    if n==0:return('Z',)
    if n%2==0:
        a,b=unpair((n-2)//2);return('B',decode(a,'t'),decode(b,'t'))
    if n%4==1:return('V',(n-1)//4)
    if n%8==3:return('EPS',decode((n-3)//8,'f'))
    return('BOUND',(n-7)//8)

def encode(a):
    k=a[0]
    if k in('T','Z'):return 0
    if k=='F':return 1
    if k=='V':return V(a[1])
    if k=='BOUND':return Bound(a[1])
    if k=='EPS':return EPS(encode(a[1]))
    return {'I':I,'E':E,'B':B}[k](encode(a[1]),encode(a[2]))

def ast_open(a,t,d=0):
    k=a[0]
    if k=='BOUND':
        if a[1]<d:return a
        if a[1]==d:return t
        raise Escape((a[1],d))
    if k=='EPS':return(k,ast_open(a[1],t,d+1))
    if k in('I','E','B'):return(k,ast_open(a[1],t,d),ast_open(a[2],t,d))
    return a

def valuation(a,model,bound=()):
    k=a[0];m,bb,ee,free=model
    if k=='T':return True
    if k=='F':return False
    if k=='Z':return 0
    if k=='V':return free[a[1]%len(free)]
    if k=='BOUND':return bound[a[1]]if a[1]<len(bound)else 0
    if k=='B':return bb[valuation(a[1],model,bound)][valuation(a[2],model,bound)]
    if k=='E':return ee[valuation(a[1],model,bound)][valuation(a[2],model,bound)]
    if k=='I':return not valuation(a[1],model,bound)or valuation(a[2],model,bound)
    if k=='EPS':return next((x for x in range(m)if valuation(a[1],model,(x,)+bound)),0)
    raise AssertionError(k)

def rand_ast(r,m,depth,d):
    if m=='f':
        if depth==0:return ('T',)if r.randrange(2)else('F',)
        if r.randrange(2):return('I',rand_ast(r,'f',depth-1,d),rand_ast(r,'f',depth-1,d))
        return('E',rand_ast(r,'t',depth-1,d),rand_ast(r,'t',depth-1,d))
    choices=['Z','V']+(['BOUND']if d else[])+(['B','EPS']if depth else[])
    k=r.choice(choices)
    if k=='Z':return(k,)
    if k=='V':return(k,r.randrange(3))
    if k=='BOUND':return(k,r.randrange(d))
    if k=='EPS':return(k,rand_ast(r,'f',depth-1,d+1))
    return(k,rand_ast(r,'t',depth-1,d),rand_ast(r,'t',depth-1,d))

def run_tests():
    r=random.Random(195);counts={}
    for m in('t','f'):
        for n in range(2048):assert encode(decode(n,m))==n
    counts['raw_roundtrips']=4096
    raw=0
    for a in range(256):
        for t in range(128):
            if not scoped(t,'t',0):assert critical(a,t)==0;continue
            try:
                x=instantiate(a,t);y=encode(ast_open(decode(a,'f'),decode(t,'t')))
                assert x==y and scoped(x,'f',0)and scoped(a,'f',1)
                assert scoped(instantiate(a,EPS(a)),'f',0)
            except Escape:assert not scoped(a,'f',1)and critical(a,t)==0
            raw+=1
    counts['raw_instantiation_cases']=raw
    checked=0
    for _ in range(1500):
        aa=rand_ast(r,'f',4,1);tt=rand_ast(r,'t',3,0);a,t=encode(aa),encode(tt)
        # Decode aliases before semantic comparison.
        aa,tt=decode(a,'f'),decode(t,'t')
        assert scoped(a,'f',1)and scoped(t,'t',0)
        out=instantiate(a,t);assert out==encode(ast_open(aa,tt))
        m=3;model=(m,[[r.randrange(m)for _ in range(m)]for _ in range(m)],[[bool(r.randrange(2))for _ in range(m)]for _ in range(m)],[r.randrange(m)for _ in range(3)])
        assert valuation(decode(out,'f'),model)==valuation(aa,model,(valuation(tt,model),))
        assert valuation(decode(critical(a,t),'f'),model)
        checked+=1
    counts['nested_substitution_and_critical_models']=checked
    for F in(False,True):
        for A in(False,True):
            for C in(False,True):
                j=lambda x: (not ((not x)or F))or F
                assert(not(j(A)and j((not A)or C)))or j(C)
                assert(not A)or j(A)
                assert(not(j(F)and((not F)or F)))or F
    counts['relative_double_negation_cases']=8
    assert critical(E(Bound(1),0),0)==0 # matrix escape
    assert critical(E(Bound(0),0),Bound(0))==0 # witness escape
    # A nested term must preserve the inner binder while opening the outer one.
    sample=E(EPS(E(Bound(1),Bound(0))),Bound(0));t=V(2)
    assert instantiate(sample,t)==E(EPS(E(t,Bound(0))),t)
    counts['specific_scope_controls']=3
    return{'status':'PROTOTYPE_PASS','counts':counts,'scope':'Exact arithmetic codec/opening and finite semantic diagnostics. Not a proof of first-order completeness or a TM/state count.'}

if __name__=='__main__':
    result=run_tests();Path(__file__).with_suffix('.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result))
