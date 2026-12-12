"""Literal Cantor-code proof search and independent small tests for the ADJ calculus.

Use Python -B arithmetic.py [path-to-postfix-word]. No special packages required.
The number 1 is the target. Finding none in a finite run proves no independence.
"""
from collections import Counter
from functools import lru_cache
from itertools import product
from math import isqrt
from pathlib import Path
import sys
import json

if not __debug__:
    raise RuntimeError("Run without -O: the checks use assertions.")

PREFIX = "HDCiRXADCXDCDACHACCCADCiHCHCACiDCiHDCiACiDCiHACCACC"

def pair(a,b):
    return (a+b)*(a+b+1)//2+b

def unpair(n):
    d=(isqrt(8*n+1)-1)//2
    b=n-d*(d+1)//2
    return d-b,b

def I(a,b):
    return 3*pair(b,a)+3

def Q(i,x):
    return 3*pair(i,x)+4

def M(h,d):
    return 3*pair(d,h)+5

def outer(n):
    if n<3:
        return (n,)
    x,y=unpair((n-3)//3)
    return [('I',y,x),('Q',x,y),('M',y,x)][n%3]

def ordered(c,d,h,j):
    assert j<=d
    return I(I(I(c,j),d),I(I(d,c),I(h,c)))

def fusion(c,d,h):
    return I(Q(d,Q(c,I(I(Q(d,c),h),h))),I(I(Q(d,Q(c,Q(d,h))),I(h,c)),c))

def gate(c,d,h):
    assert c!=h
    x,y,z,r=M(h,d),M(c,d),M(d,d),Q(c,h)
    L=I(I(I(y,x),I(I(x,I(r,y)),I(z,c))),c)
    return I(I(I(x,Q(c,x)),Q(c,I(Q(d,L),I(I(y,r),c)))),I(d,c))

def postfix(s,c,d,h,combine=I,succ=lambda a:a+1):
    """Read the gate only, after the forced generalization, O and B."""
    assert s.startswith(PREFIX) and s.endswith('GF')
    stack=[]
    for digit in s[len(PREFIX):-2]:
        if digit in 'AHD':
            stack.append(dict(A=c,H=h,D=d)[digit])
        elif digit=='C':
            b=stack.pop()
            a=stack.pop()
            stack.append(combine(a,b))
        else:
            assert digit=='i'
            stack[-1]=succ(stack[-1])
    assert len(stack)==1
    return stack.pop()

def structural(s):
    """Return the exact symbolic gate for a given postfix suffix."""
    def imp(a,b):return ('I',a,b)
    def succ(expr):
        tag,a,b=expr
        assert tag in ('I','Q')
        return ('Q' if tag=='I' else 'M',b,a)
    return postfix(s,'c','d','h',imp,succ)

def axioms(s,stage):
    for c,d,h in product(range(stage+1),repeat=3):
        if max(c,d,h)!=stage:continue
        for j in range(d+1):
            yield ordered(c,d,h,j),('O',c,d,h,j)
        yield fusion(c,d,h),('B',c,d,h)
        if c!=h:
            yield postfix(s,c,d,h),('G',c,d,h)

def proof_search(s):
    """Yield each new literal natural number and its justification in a fair order.

    At stage n include leaves on labels through n. Close one layer under
    generalization at labels through n and detachment of earlier lines.
    A derivation with labels <=m and depth d appears by stage m+d.
    """
    seen={0:('zero',)}
    yield 0,0,seen[0]
    n=0
    while True:
        old=list(seen)
        for f,w in axioms(s,n):
            if f not in seen:
                seen[f]=w
                yield n,f,w
        for a in old:
            root=outer(a)
            if root[0]=='I':
                _,p,q=root
                if p in seen and q not in seen:
                    seen[q]=('MP',a,p)
                    yield n,q,seen[q]
            for i in range(n+1):
                g=Q(i,a)
                if g not in seen:
                    seen[g]=('GEN',i,a)
                    yield n,g,seen[g]
        n+=1

def check_line(s,f,w,done):
    tag,*args=w
    if tag=='zero':return f==0
    if tag=='O':
        c,d,h,j=args
        return j<=d and f==ordered(c,d,h,j)
    if tag=='B':return f==fusion(*args)
    if tag=='G':return args[0]!=args[2] and f==postfix(s,*args)
    if tag=='MP':
        a,b=args
        return a in done and b in done and I(b,f)==a
    if tag=='GEN':
        i,a=args
        return a in done and f==Q(i,a)
    return False

def linear_bootstrap(s):
    """Construct a nontrivial identity proof by literal ordered leaves and MP."""
    done=set()
    def line(f,w):
        assert check_line(s,f,w,done)
        done.add(f)
        return f
    def a1(a,b,c,d):return line(ordered(a,c,d,b),('O',a,c,d,b))
    def mp(f,x):
        op,p,q=outer(f)
        assert op=='I' and p==x
        return line(q,('MP',f,x))
    def a2(a,b,c,d,e):
        return mp(a1(I(b,d),a,I(I(a,b),I(c,b)),e),a1(b,d,a,c))
    def a3(a,b,c,d,e,f):
        return mp(a1(I(I(d,b),I(e,b)),I(b,c),I(a,I(b,c)),f),a2(d,b,e,c,a))
    def a4(a,b,c,d):return mp(a3(I(b,0),b,c,I(b,c),d,a),a1(b,0,I(b,c),d))
    def a5(a,b,c):return mp(a4(0,a,b,c),0)
    def a6(a,b,c,d):return mp(a1(I(b,c),b,I(a,b),d),a5(b,c,a))
    def identity(a):
        step=mp(a6(I(a,0),a,a,0),a5(a,0,a))
        return mp(step,0)
    line(0,('zero',))
    for a in (0,1,2,3,7,20,57):
        assert identity(a)==I(a,a)
    return len(done), max(n.bit_length() for n in done)

def sufficiency(s):
    """Check the local interface consumed by the paper, including all variants.

    The outer gate must match syntactically. Its two subformulas are
    accepted by truth tables on independent slots. This finite propositional
    test does not replace the modal proof.
    """
    g=structural(s)
    i='I'
    b='Q'
    x,y,r,z,t=('M','h','d'),('M','c','d'),('Q','c','h'),('M','d','d'),('M','h','h')
    L=g[1][2][2][1][2]
    P=g[1][2][2][2][1]
    assert g==(i,(i,(i,x,(b,'c',x)),(b,'c',(i,(b,'d',L),(i,P,'c')))),(i,'d','c'))
    for X,Y,R,Z,T,H,C in product((False,True),repeat=7):
        w={x:X,y:Y,r:R,z:Z,t:T,'h':H,'c':C}
        def val(f):
            if f in w:return w[f]
            assert f[0]==i
            return not val(f[1]) or val(f[2])
        l,p=val(L),val(P)
        if R and not H:continue
        assumptions=(X,Y,R,Z,T,H,C)
        retention=not Y or X
        upper=not X or not R or Y
        if Z and T and retention and upper:
            assert l,('forward matrix',assumptions)
        if not C and Z and T and (not Y or R) and retention and upper:
            assert p,('forward point',assumptions)
        if not C and p:
            assert not Y or H,('point missing',assumptions)
        if not C and l:
            assert retention,('old member lost',assumptions)
            assert upper,('extra member',assumptions)
            if R and X==Z==T:
                assert Y,('diagonal not empty',assumptions)
    return {'matrix':str(L),'point':str(P)}

def cons(x,p):
    tail=max(x,1)
    n=max(1,p.bit_length())
    block=((1<<n)-1)<<(n+1)|p
    head=1<<(2*n+1)|block
    t=tail.bit_length()-1
    return (head<<t)|(tail^1<<t)

def members(x):
    s=bin(x)[3:]
    while '0' in s:
        n=s.index('0')
        if n==0 or len(s)<2*n+1 or n>1 and s[n+1]=='0':
            break
        yield int(s[n+1:2*n+1],2)
        s=s[2*n+1:]

def list_tests():
    for x in range(512):
        data=list(members(x))
        assert all(p.bit_length()<x.bit_length() for p in data)
        for p in range(65):
            y=cons(x,p)
            assert list(members(y))==[p,*data]
            assert y.bit_length()==max(1,x.bit_length())+1+2*max(1,p.bit_length())
    return 512*65

x0,y0,r0,z0='HDCii','ADCii','HACi','DDCii'
L0=y0+x0+'C'+x0+r0+y0+'CC'+z0+'ACCCAC'
sample=PREFIX+x0+x0+'ACiC'+L0+'DCi'+y0+r0+'CACCACiCDACCGF'

def report(s,last_stage=2):
    result=sufficiency(s)
    seen=set()
    counts=Counter()
    for i,f,w in proof_search(s):
        if i>last_stage:break
        assert f not in seen
        assert check_line(s,f,w,seen)
        seen.add(f)
        assert f!=1
        counts[w[0]]+=1
    for a,b in product(range(200),repeat=2):
        for op in (I,M,Q):
            n=op(a,b)
            assert outer(n)==(op.__name__,a,b)
            assert n>max(a,b)
    if s==sample:
        for c,d,h in product(range(4),repeat=3):
            if c!=h:
                assert gate(c,d,h)==postfix(s,c,d,h)
    a,b=linear_bootstrap(s)
    result.update(new_proofs_by_rule=dict(counts),proofs=len(seen),max_bits=max(f.bit_length() for f in seen),identity_lines=a,identity_max_bits=b,cons_cases=list_tests(),constructors=120000)
    return result

if __name__=="__main__":
    s=(Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name('gate147.txt')).read_text().strip()
    print(json.dumps(report(s),indent=2))
