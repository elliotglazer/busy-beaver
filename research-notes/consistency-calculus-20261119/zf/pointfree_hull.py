"""Explicit variable-free relation-term compiler and pointed-hull pricing.

Terms use only I,E,R,Fst,Snd, union, complement, converse, composition.
This is a syntax/semantics experiment, NOT an axiom basis or TM compiler.
R is a schema placeholder for a definable binary relation with parameters.
"""
from pathlib import Path
from functools import lru_cache
from itertools import product
import json, hashlib
ROOT=Path(__file__).resolve().parent
I=('I',);E=('E',);R=('R',);FST=('Fst',);SND=('Snd',)
def union(a,b):return ('union',a,b)
def neg(a):return ('complement',a)
def converse(a):return ('converse',a)
def comp(a,b):return ('compose',a,b)
def meet(a,b):return neg(union(neg(a),neg(b)))
def test(a):return meet(I,a)
def pnot(a):return meet(I,neg(a))
def projection(i):
    r=FST
    for _ in range(i):r=comp(SND,r)
    return r
def compile_formula(f,env=()):
    tag=f[0]
    if tag in ('mem','eq','rel'):
        p,q=projection(env.index(f[1])),projection(env.index(f[2]))
        middle={'mem':E,'eq':I,'rel':R}[tag]
        return test(comp(comp(p,middle),converse(q)))
    if tag=='not':return pnot(compile_formula(f[1],env))
    if tag in ('and','or','imp'):
        a,b=compile_formula(f[1],env),compile_formula(f[2],env)
        return {'and':meet,'or':union,'imp':lambda x,y:union(pnot(x),y)}[tag](a,b)
    if tag in ('all','ex'):
        body=compile_formula(f[2],(f[1],)+env)
        if tag=='all':body=pnot(body)
        result=comp(comp(converse(SND),body),SND)
        return pnot(result)if tag=='all'else result
    raise ValueError(tag)

def nodes(t):return 1+sum(nodes(c)for c in t[1:]if isinstance(c,tuple))
def dag(t):
    found=set()
    def visit(x):
        if x in found:return
        found.add(x)
        for c in x[1:]:
            if isinstance(c,tuple):visit(c)
    visit(t);return found

@lru_cache(None)
def normalize(t):
    if len(t)==1:return t
    op=t[0];cs=tuple(normalize(c)for c in t[1:])
    if op=='complement'and cs[0][0]=='complement':return cs[0][1]
    if op=='converse'and cs[0][0]=='converse':return cs[0][1]
    if op=='converse'and cs[0]==I:return I
    if op=='union':
        if cs[0]==cs[1]:return cs[0]
        return (op,)+tuple(sorted(cs))
    if op=='compose':
        if cs[0]==I:return cs[1]
        if cs[1]==I:return cs[0]
    return (op,)+cs

def pointed_hull():
    mem=lambda x,y:('mem',x,y); rel=lambda x,y:('rel',x,y)
    imp=lambda a,b:('imp',a,b);both=lambda a,b:('and',a,b)
    all=lambda x,a:('all',x,a);ex=lambda x,a:('ex',x,a)
    subset=all('a',imp(mem('a','u'),mem('a','z')))
    response=imp(ex('v',rel('u','v')),ex('w',both(mem('w','C'),rel('u','w'))))
    closure=all('z',imp(mem('z','C'),both(ex('p',rel('p','z')),all('u',imp(subset,response)))))
    pointed=imp(rel('u0','v0'),mem('v0','C'))
    return all('u0',all('v0',ex('C',both(pointed,closure))))

def finite_check():
    # Disjoint value/environment objects, enough bounded environments for each
    # test's quantifier depth. This checks the translation, not a ZF model.
    vals=[('v',0),('v',1)]
    envs=[('e',xs)for k in range(4)for xs in product(range(2),repeat=k)]
    carrier=vals+envs;universe={(x,y)for x in carrier for y in carrier}
    ident={(x,x)for x in carrier}
    def compose(a,b):
        targets={}
        for y,z in b:targets.setdefault(y,set()).add(z)
        return {(x,z)for x,y in a for z in targets.get(y,())}
    fst={(('e',xs),('v',xs[0]))for _,xs in envs if xs}
    snd={(('e',xs),('e',xs[1:]))for _,xs in envs if xs}
    formulas=[
        ('all','x',('eq','x','x')),
        ('all','x',('ex','y',('eq','x','y'))),
        ('ex','x',('all','y',('eq','x','y'))),
        ('all','x',('all','y',('imp',('mem','x','y'),('rel','y','x')))),
        ('ex','x',('all','y',('ex','z',('and',('eq','x','z'),('or',('mem','y','z'),('not',('mem','y','z'))))))),
        ('all','x',('ex','y',('and',('rel','x','y'),('not',('eq','x','y'))))),
    ]
    checks=0
    for mask in range(16):
        e={(('v',a),('v',b))for a,b in product(range(2),repeat=2)if mask&(1<<(2*a+b))}
        r={(y,x)for x,y in e}
        bases={'I':ident,'E':e,'R':r,'Fst':fst,'Snd':snd}
        @lru_cache(None)
        def relval(t):
            op=t[0]
            if op in bases:return bases[op]
            if op=='union':return relval(t[1])|relval(t[2])
            if op=='complement':return universe-relval(t[1])
            if op=='converse':return {(y,x)for x,y in relval(t[1])}
            if op=='compose':return compose(relval(t[1]),relval(t[2]))
            raise ValueError(op)
        def folval(f,assignment):
            op=f[0]
            if op in ('eq','mem','rel'):
                a,b=('v',assignment[f[1]]),('v',assignment[f[2]])
                return a==b if op=='eq'else(a,b)in(e if op=='mem'else r)
            if op=='not':return not folval(f[1],assignment)
            if op in ('and','or','imp'):
                a,b=folval(f[1],assignment),folval(f[2],assignment)
                return a and b if op=='and'else a or b if op=='or'else not a or b
            truths=[folval(f[2],{**assignment,f[1]:i})for i in range(2)]
            return all(truths)if op=='all'else any(truths)
        for f in formulas:
            t=compile_formula(f)
            actual=(('e',()),('e',()))in relval(t)
            expected=folval(f,{})
            assert actual==expected,(f,mask,expected,actual)
            assert relval(normalize(t))==relval(t),(f,mask,'normalization')
            checks+=1
    return checks

f=pointed_hull();t=compile_formula(f);unique=dag(t)
normalized=normalize(t)
operations={op:sum(x[0]==op for x in unique)for op in ['I','E','R','Fst','Snd','union','complement','converse','compose']}
report={'status':'POINTFREE_SYNTAX_TRANSLATION_ONLY','formula_tree_nodes':nodes(f),'relation_tree_nodes':nodes(t),'relation_DAG_nodes':len(unique),'DAG_operation_counts':operations,'normalized_relation_tree_nodes':nodes(normalized),'normalized_relation_DAG_nodes':len(dag(normalized)),'finite_semantic_comparisons':finite_check(),'literal_machine_states':None,'important_limits':['R is a schema placeholder, not an unrestricted second-order quantifier.','No complete equational axiom basis or PA-internal proof translation has yet been supplied.','Relation term and DAG counts are NOT machine states or emitted register instructions.']}
(ROOT/'pointfree-hull-term.json').write_text(json.dumps(t)+'\n')
(ROOT/'pointfree-hull-normalized.json').write_text(json.dumps(normalized)+'\n')
(ROOT/'pointfree-hull-formula.json').write_text(json.dumps(f)+'\n')
(ROOT/'pointfree-receipt.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(report))
