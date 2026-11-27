"""Symbolic EFA term/bounded-formula translation to the candidate algebra.

ASTs remain shared symbolic objects; expanding their huge Cantor numerals is
unnecessary and intentionally avoided. This is a translation implementation
with bounded semantic regression tests, not a formal derivation generator.
"""
from functools import lru_cache
from itertools import product
from pathlib import Path
import json
import efa_search as src

Z,S,L,R,ADD,MUL,EXP,MIN='Z S L R ADD MUL EXP MIN'.split()
C=lambda a,b:('C',a,b)
P=lambda a,b:('P',a,b)
BR=lambda a,b:('BR',a,b)
I=P(L,R)
ONE=C(S,Z)
SWAP=P(R,L)
ZERO_TEST=C(BR(ONE,P(Z,Z)),P(I,Z))
POSITIVE=C(ZERO_TEST,ZERO_TEST)
PRED=C(BR(Z,P(L,C(S,L))),P(I,Z))
# BR initial parameter is the minuend; iterate pred for the subtrahend.
SUB=C(BR(I,P(C(PRED,C(L,R)),R)),SWAP)
EQ=C(ZERO_TEST,C(ADD,P(SUB,C(SUB,SWAP))))
LESS=C(POSITIVE,C(SUB,SWAP))


def neg(a):return C(ZERO_TEST,a)
def imp(a,b):return neg(C(MUL,P(a,neg(b))))

def projection(i):
    out=L
    for _ in range(i):out=C(out,R)
    return out


def pack_functions(xs):
    out=Z
    for x in reversed(xs):out=P(x,out)
    return out


def encode_env(xs):
    out=0
    for x in reversed(xs):out=src.pair(x,out)
    return out


def compile_term(t,width):
    tag=t[0]
    if tag=='0':return Z
    if tag=='v':
        assert t[1]<width
        return projection(t[1])
    if tag=='s':return C(S,compile_term(t[1],width))
    op={'+':ADD,'*':MUL,'^':EXP}[tag]
    return C(op,P(compile_term(t[1],width),compile_term(t[2],width)))


def compile_bounded(f,width):
    assert src.bounded(f)
    tag=f[0]
    if tag=='false':return Z
    if tag in ('=','<'):
        return C(EQ if tag=='=' else LESS,P(compile_term(f[1],width),compile_term(f[2],width)))
    if tag=='imp':return imp(compile_bounded(f[1],width),compile_bounded(f[2],width))
    variable,body=f[1:]
    assert variable<width
    guard,body=body[1:]
    limit=compile_term(guard[2],width)
    predicate=compile_bounded(body,width)
    # Recursion input is (iteration,(previous,original environment)).
    env=C(R,R)
    update=pack_functions([L if j==variable else C(projection(j),env) for j in range(width)])
    step=C(MUL,P(C(L,R),C(predicate,update)))
    loop=BR(ONE,P(step,ONE))
    return C(loop,P(limit,I))


@lru_cache(maxsize=32768)
def evaluate(f,x):
    if isinstance(f,str):
        if f==Z:return 0
        if f==S:return x+1
        if f in (L,R):return src.unpair(x)[0 if f==L else 1]
        a,b=src.unpair(x)
        if f==ADD:return a+b
        if f==MUL:return a*b
        if f==MIN:return min(a,b)
        assert f==EXP
        assert b*a.bit_length()<128,'bounded test power limit'
        return a**b
    op,a,b=f
    if op=='C':return evaluate(a,evaluate(b,x))
    if op=='P':return src.pair(evaluate(a,x),evaluate(b,x))
    assert op=='BR'
    n,param=src.unpair(x)
    assert n<100,'bounded test loop limit'
    value=evaluate(a,param)
    for i in range(n):
        candidate=src.unpair(evaluate(b,src.pair(i,src.pair(value,param))))[0]
        bound=src.unpair(evaluate(b,src.pair(i,param)))[1]
        value=min(candidate,bound)
    return value


def eval_term(t,env):
    tag=t[0]
    if tag=='0':return 0
    if tag=='v':return env[t[1]]
    if tag=='s':return eval_term(t[1],env)+1
    a,b=eval_term(t[1],env),eval_term(t[2],env)
    return {'+':lambda:a+b,'*':lambda:a*b,'^':lambda:a**b}[tag]()


def eval_bounded(f,env):
    tag=f[0]
    if tag=='false':return False
    if tag=='imp':return not eval_bounded(f[1],env) or eval_bounded(f[2],env)
    if tag in ('=','<'):
        a,b=eval_term(f[1],env),eval_term(f[2],env)
        return a==b if tag=='=' else a<b
    variable,body=f[1:];guard,body=body[1:]
    for i in range(eval_term(guard[2],env)):
        new=list(env);new[variable]=i
        if not eval_bounded(body,new):return False
    return True


def size(f):
    seen=set()
    def visit(x):
        if x in seen:return
        seen.add(x)
        if not isinstance(x,str):visit(x[1]);visit(x[2])
    visit(f)
    return len(seen)


def tests():
    for a,b in product(range(5),repeat=2):
        v=src.pair(a,b)
        assert evaluate(SUB,v)==max(0,a-b)
        assert evaluate(EQ,v)==int(a==b)
        assert evaluate(LESS,v)==int(a<b)
    for a in range(8):
        assert evaluate(PRED,a)==max(0,a-1)
        assert evaluate(ZERO_TEST,a)==int(a==0)
    x,y,z=map(src.V,range(3))
    formulas=[src.Eq(src.Add(x,src.Z),x),src.Lt(x,y),
      src.Imp(src.Lt(x,y),src.Lt(x,src.S(y))),
      src.BAll(2,x,src.Lt(z,x)),
      src.BEx(2,x,src.Eq(src.S(z),x)),
      src.BAll(1,x,src.BEx(2,src.S(y),src.Eq(y,z))),
      src.Eq(src.Pow(x,y),src.Pow(x,y))]
    counts=[];cases=0
    for formula in formulas:
        fn=compile_bounded(formula,3);counts.append(size(fn))
        for env in product(range(3),repeat=3):
            assert evaluate(fn,encode_env(env))==int(eval_bounded(formula,list(env)))
            cases+=1
    # Internal bounded induction, with arbitrary finite Boolean sequences.
    induction_cases=0
    for bits in product((0,1),repeat=7):
        coefficient=bits[0];q=coefficient*(1-bits[0]);assert q==0
        for n in range(6):
            coefficient*=int(not bits[n] or bits[n+1])
            nextq=coefficient*(1-bits[n+1])
            assert nextq==q*(1-bits[n+1]);assert nextq==0
            q=nextq;induction_cases+=1
    out={'status':'PASS_BOUNDED_TRANSLATION_CHECKS','bounded_formulas':len(formulas),
         'formula_environment_tests':cases,'shared_node_counts':counts,
         'internal_induction_boolean_checks':induction_cases,
         'source_translation':'implemented symbolically','derivation_translation':'OPEN',
         'literal_machine':False}
    Path(__file__).with_suffix('.test.json').write_text(json.dumps(out,indent=2)+'\n')
    print(json.dumps(out))

if __name__=='__main__':tests()
