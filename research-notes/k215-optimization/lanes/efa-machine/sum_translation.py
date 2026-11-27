"""Explicit EFA-1 bounded-formula translation into the frozen SUM basis.

The translation constructs terms, not proofs. Bounded semantic tests below are
regression checks; the derivation-level converse remains a separate obligation.
No binary-power primitive is added to the seven-constant candidate language.
"""
from pathlib import Path
from functools import lru_cache
from itertools import product
import json
import efa_search as src

Z,S,L,R,ADD,SUB,EXP='Z S L R ADD SUB EXP'.split()
C=lambda f,g:('C',f,g)
P=lambda f,g:('P',f,g)
SUM=lambda f,g:('SUM',f,g)
I=P(L,R);ONE=C(S,Z)
N=C(SUB,P(ONE,I))
MUL=SUM(Z,R)

def proj(i):
    out=L
    for _ in range(i):out=C(out,R)
    return out

def pack(xs):
    out=Z
    for x in reversed(xs):out=P(x,out)
    return out

def env(xs):
    out=0
    for x in reversed(xs):out=src.pair(x,out)
    return out

# An expression DSL for displaying explicit elementary definitions.
V=lambda i:('v',i)
K=lambda i:('k',i)
E=lambda op,*xs:(op,*xs)
NEG=lambda x:E('zero',x)
LE=lambda x,y:NEG(E('sub',x,y))
LT=lambda x,y:NEG(NEG(E('sub',y,x)))
EQ=lambda x,y:NEG(E('add',E('sub',x,y),E('sub',y,x)))
ALL=lambda i,n,p:NEG(E('sum',i,n,NEG(p)))

def compile_expr(t,width):
    op,*args=t
    if op=='v':assert 0<=args[0]<width;return proj(args[0])
    if op=='k':
        out=Z
        for _ in range(args[0]):out=C(S,out)
        return out
    if op in ('zero','exp','succ'):
        return C({'zero':N,'exp':EXP,'succ':S}[op],compile_expr(args[0],width))
    if op=='sum':
        var,bound,body=args
        assert var<width
        limit=compile_expr(bound,width);fn=compile_expr(body,width)
        update=pack([L if j==var else C(proj(j),R) for j in range(width)])
        return C(SUM(Z,C(fn,update)),P(limit,I))
    fn={'add':ADD,'sub':SUB,'mul':MUL,'quo':QUO}[op]
    return C(fn,P(*(compile_expr(x,width) for x in args)))

# Quotient(a,b)=sum_{j<a} [(j+1)b <= a]. Only positive b are used by POW.
# Its chosen total extension at b=0 returns a, but no proof relies on that case.
QUO=None
quo_expr=E('sum',2,V(0),LE(E('mul',E('succ',V(2)),V(1)),V(0)))
QUO=compile_expr(quo_expr,3)
# Drop the unused third coordinate of the helper environment.
QUO=C(QUO,pack([L,R,Z]))

# Count y-digit strings in base 2^x whose digits are below x.
# z < 2^(x*y), i<y, digit_i(z) = floor(z/2^(x*i)) modulo 2^x.
x,y,z,i=map(V,range(4))
base=E('exp',x)
quot=E('quo',z,E('exp',E('mul',x,i)))
digit=E('sub',quot,E('mul',base,E('quo',quot,base)))
power_expr=E('sum',2,E('exp',E('mul',x,y)),ALL(3,y,LT(digit,x)))
POW=compile_expr(power_expr,4)
POW=C(POW,pack([L,R,Z,Z]))

def compile_term(t,width):
    op=t[0]
    if op=='0':return Z
    if op=='v':assert t[1]<width;return proj(t[1])
    if op=='s':return C(S,compile_term(t[1],width))
    fn={'+':ADD,'*':MUL,'^':POW}[op]
    return C(fn,P(compile_term(t[1],width),compile_term(t[2],width)))

def compile_bounded(f,width):
    assert src.bounded(f)
    op=f[0]
    if op=='false':return C(N,ONE)
    if op in ('=','<'):
        a,b=compile_term(f[1],width),compile_term(f[2],width)
        if op=='=':return C(N,C(ADD,P(C(SUB,P(a,b)),C(SUB,P(b,a)))))
        return C(N,C(N,C(SUB,P(b,a))))
    if op=='imp':
        a,b=compile_bounded(f[1],width),compile_bounded(f[2],width)
        return C(N,C(SUB,P(a,b)))
    variable,body=f[1:];guard,body=body[1:]
    limit=compile_term(guard[2],width);predicate=compile_bounded(body,width)
    update=pack([L if j==variable else C(proj(j),R) for j in range(width)])
    bad=C(N,C(predicate,update))
    return C(N,C(SUM(Z,bad),P(limit,I)))

@lru_cache(maxsize=100000)
def evaluate(f,x):
    if isinstance(f,str):
        if f==Z:return 0
        if f==S:return x+1
        if f==EXP:assert x<20,'bounded test exponential cap';return 2**x
        if f in (L,R):return src.unpair(x)[0 if f==L else 1]
        a,b=src.unpair(x)
        if f==ADD:return a+b
        assert f==SUB;return max(0,a-b)
    op,a,b=f
    if op=='C':return evaluate(a,evaluate(b,x))
    if op=='P':return src.pair(evaluate(a,x),evaluate(b,x))
    assert op=='SUM'
    n,param=src.unpair(x)
    assert n<2000,'bounded test summation cap'
    return evaluate(a,param)+sum(evaluate(b,src.pair(j,param)) for j in range(n))

def node_count(t):
    seen=set()
    def walk(f):
        if f in seen:return
        seen.add(f)
        if not isinstance(f,str):walk(f[1]);walk(f[2])
    walk(t);return len(seen)

def main():
    from efa_translate import eval_bounded
    quotcases=powercases=0
    for a,b in product(range(9),range(1,6)):
        assert evaluate(QUO,src.pair(a,b))==a//b;quotcases+=1
    for a,b in product(range(3),range(4)):
        assert evaluate(POW,src.pair(a,b))==a**b;powercases+=1
    x,y,z=map(src.V,range(3))
    formulas=[src.Eq(src.Add(x,src.Z),x),src.Lt(x,y),
        src.Imp(src.Lt(x,y),src.Lt(x,src.S(y))),
        src.BAll(2,x,src.Lt(z,x)),
        src.BEx(2,x,src.Eq(src.S(z),x)),
        src.BAll(1,x,src.BEx(2,src.S(y),src.Eq(y,z))),
        src.Eq(src.Pow(x,y),src.Pow(x,y)),
        src.Lt(src.Pow(x,y),src.S(src.Pow(y,x)))]
    cases=0;counts=[]
    for formula in formulas:
        fn=compile_bounded(formula,3);counts.append(node_count(fn))
        assert fn[0]=='C' and fn[1]==N,'every predicate has the proved induction form'
        for values in product(range(3),repeat=3):
            assert evaluate(fn,env(values))==int(eval_bounded(formula,list(values)))
            cases+=1
    out={'status':'PASS_BOUNDED_SUM_TRANSLATION_CHECKS','quotient_cases':quotcases,
        'power_cases':powercases,'formula_cases':cases,'formula_node_counts':counts,
        'quotient_nodes':node_count(QUO),'power_nodes':node_count(POW),
        'all_predicates_outer_zero_test':True,'extra_function_primitives':[],
        'derivation_translation_complete':False}
    Path(__file__).with_suffix('.test.json').write_text(json.dumps(out,indent=2)+'\n')
    print(json.dumps(out))

if __name__=='__main__':main()
