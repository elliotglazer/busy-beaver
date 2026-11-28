"""Check the emitted numerical formula against separately stated first-order axioms.

Quantifiers use de Bruijn variables. Each Boolean layer is compared by its
complete truth table with recursively normalized quantified expressions as atoms.
"""
from functools import cache
from zschema import term

def imp(u,v):return ('i',u,v)
def neg(u):return ('n',u)
def conj(*args):return ('and',*args)
def either(u,v):return ('or',u,v)
def iff(u,v):return ('iff',u,v)
def all_(x,u):return ('all',x,u)
def exists(x,u):return neg(all_(x,neg(u)))
def mem(x,y):return ('m',x,y)
def eq(x,y):return ('e',x,y)
def filt(x,a):return ('filter',x,a)
def inside(x,y,f):return all_(x,imp(mem(x,y),f))
def subset(x,y):return inside('element',x,mem('element',y))
def co(x,y):return all_('child',iff(mem('child',x),mem('child',y)))
def suc(x,y):
    return all_('member',iff(mem('member',y),either(mem('member',x),co('member',x))))

def target(mode):
    x,a,y,s='x','bound','y','set'
    fx=filt(x,a)
    if 'anchor' in mode:
        cover=imp(subset(x,a),imp(either(fx,conj(mem(a,s),subset(a,x))),mem(x,s)))
        axi=all_(x,conj(imp(mem(x,s),fx),cover))
    else:
        cover=imp(conj(subset(x,a),fx),mem(x,s))
        upper=imp(exists(y,conj(mem(y,s),co(y,x))),fx)
        axi=all_(x,conj(upper,cover))
    emp=all_(x,neg(mem(x,a)))
    full=all_(x,fx)
    if 'frege' in mode:
        strict=conj(subset(x,y),neg(subset(y,x)))
        seed=inside(x,s,conj(subset(x,s),exists(y,conj(mem(y,s),strict))))
    elif 'select' in mode:
        seed=all_(x,imp(conj(fx,exists(y,conj(mem(y,s),suc(y,x)))),mem(x,s)))
    else:
        seed=inside(x,s,exists(y,conj(mem(y,s),suc(x,y))))
    side=imp(emp,seed) if 'select' in mode else imp(conj(emp,full),seed)
    setrow=exists(s,conj(axi,side))
    e=eq('h','d');m=mem('h','d')
    return conj(imp(e,all_('p',e)),imp(m,all_('p',m)),imp(e,eq('d','h')),setrow)

def decode(t,p,mode):
    def var(v):
        if v=='A':return 'p'
        if v=='D':return 'd'
        if v=='H':return 'h'
        if isinstance(v,tuple):
            assert v[:2]==('+','A')
            return p+v[2]
        assert v>0
        return v
    if t==1:return ('false',)
    if t=='A':return filt(1,2)
    op,l,r=t
    if op=='Q':return all_(var(r),decode(l,p,mode))
    if op=='I':return imp(decode(l,p,mode),decode(r,p,mode))
    assert op in ('M','E')
    a,b=var(l),var(r)
    assert a!=b
    return (mem if op=='M' else eq)(a,b)

def canonical(f,environment):
    # Use one decision diagram for Boolean connectives; quantified formulas
    # are atoms, with their own checked canonical body.
    def test(name):return (name,False,True)
    @cache
    def flip(t):
        if isinstance(t,bool):return not t
        name,l,r=t
        return name,flip(l),flip(r)
    @cache
    def and2(t,u):
        if t is False or u is False:return False
        if t is True:return u
        if u is True or u==t:return t
        n=min(t[0],u[0])
        tl,tr=t[1:] if t[0]==n else (t,t);ul,ur=u[1:] if u[0]==n else (u,u)
        l,r=and2(tl,ul),and2(tr,ur)
        return l if l==r else (n,l,r)
    def walk(t,env):
        op,*args=t
        if op=='false':return False
        if op in ('m','e','filter'):
            return test((op,*(env.index(x) for x in args)))
        if op=='all':
            x,body=args
            return test(('all',repr(walk(body,(x,)+env))))
        if op=='n':return flip(walk(args[0],env))
        vals=[walk(a,env) for a in args]
        if op=='and':
            v=True
            for w in vals:v=and2(v,w)
            return v
        a,b=vals
        if op=='or':return flip(and2(flip(a),flip(b)))
        if op=='i':return flip(and2(a,flip(b)))
        assert op=='iff'
        return and2(flip(and2(a,flip(b))),flip(and2(b,flip(a))))
    return walk(f,tuple(environment))

def verify(mode):
    ast=term(mode)
    expected=canonical(target(mode),['bound','h','d','p'])
    for p in [*range(12),100_000]:
        actual=canonical(decode(ast,p,mode),[2,'h','d','p'])
        assert actual==expected,(mode,p)
    return dict(alpha_and_propositional_comparison=True,checked_matrix_name_cases=13)
