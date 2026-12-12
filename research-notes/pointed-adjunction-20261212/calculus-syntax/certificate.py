"""Build a symbolic Hilbert record for the masked identities and AS axioms.

Run python -B certificate.py [gate147.txt] [optional-proof.json].
Node IDs share exact constructor trees. Box labels are the formula trees
themselves. A cached proof is always absolute. The only macro rule is
positive propositional consequence, verified on implication truth functions.
"""
from collections import Counter
from functools import lru_cache
from pathlib import Path
import json,sys
import arithmetic as A
if not __debug__:
    raise RuntimeError("Run without -O")
sys.setrecursionlimit(9000)

# Keep canonical DAG node IDs distinct from the huge denoted natural numbers.
terms=[(0,),(1,),(2,)]
@lru_cache(None)
def node(op,a,b):
    assert op in ('I','Q','M') and a<len(terms) and b<len(terms)
    terms.append((op,a,b))
    return len(terms)-1

def I(a,b):return node('I',a,b)
def box(a,b):return node('Q',a,b)
def M(a,b):return node('M',a,b)
def dis(a,b):return I(I(a,b),b)
def chain(*xs):
    z=xs[-1]
    for a in xs[-2::-1]:z=I(a,z)
    return z
F=box(0,1)
def neg(a):return I(a,F)
def and2(a,b):return neg(I(a,neg(b)))
def both(*xs):
    z=xs[-1]
    for a in xs[-2::-1]:z=and2(a,z)
    return z
def eq(a,b):return both(I(a,b),I(b,a))
def dia(a,x):return neg(box(a,neg(x)))
def rel(x):return dis(F,x)
def stable(a,x):return I(x,box(a,x))
def pre(a,b,x):return I(box(a,box(b,x)),box(b,box(a,x)))
def display(i,depth=7):
    n=terms[i]
    if len(n)==1:return str(i)
    if depth<1:return f'#{i}'
    op,a,b=n
    return op+"("+display(a,depth-1)+","+display(b,depth-1)+")"

# Reduced ordered BDDs for propositional consequence. Nothing knows the
# truth of 0 except the explicit zero axiom. Boxes and incidence are opaque.
bdd=[(10**12,0,0),(10**12,1,1)]
@lru_cache(None)
def split(v,lo,hi):
    if lo==hi:return lo
    bdd.append((v,lo,hi))
    return len(bdd)-1
@lru_cache(None)
def imp(t,u):
    if t==0 or u==1 or t==u:return 1
    if t==1:return u
    a,l,r=bdd[t]
    b,m,n=bdd[u]
    if a<b:m=n=u
    if b<a:l=r=t
    return split(min(a,b),imp(l,m),imp(r,n))
@lru_cache(None)
def truth(x):
    e=terms[x]
    if e[0]!='I':return split(x,0,1)
    return imp(truth(e[1]),truth(e[2]))
def entails(xs,y):
    if len(bdd)>60000:
        split.cache_clear()
        imp.cache_clear()
        truth.cache_clear()
        del bdd[2:]
    g=truth(y)
    for a in reversed(xs):
        g=imp(truth(a),g)
    return g==1

# Proof database maps actual absolute theorem nodes to steps.
proof={0:("zero",)}
def put(y,tag,*args):
    if y not in proof:proof[y]=(tag,*args)
    return y
def P(y,*xs):
    if y in proof:return y
    for x in xs:
        assert x in proof,("missing premise",display(x))
    if not entails(xs,y):
        raise ValueError("bad consequence\n  "+"\n  ".join(display(x)for x in xs)+"\n |- "+display(y))
    return put(y,'P',*xs)
def R(y,*xs,abs0=()):
    P(rel(y),*(rel(x)for x in xs),*abs0)
    return y
def ag(a,x):
    assert x in proof
    return put(box(a,x),'GEN',a,x)
def fusion(p,a,y):
    expr=I(box(a,box(p,dis(box(a,p),y))),I(I(box(a,box(p,box(a,y))),I(y,p)),p))
    return put(expr,'B',p,a,y)

def parse_gate(tree,c,d,h):
    def rec(t):
        if isinstance(t,str):return {'c':c,'d':d,'h':h}[t]
        return node(t[0],rec(t[1]),rec(t[2]))
    return rec(tree)
def gate(c,d,h):
    assert c!=h
    g=parse_gate(gg,c,d,h)
    return put(g,'G',c,d,h)
def terms_at(f,*path):
    for k in path:f=terms[f][k]
    return f

# Absolute modal suppliers.
@lru_cache(None)
def long(a,p,y):
    premise=dis(box(a,p),y)
    assert premise in proof
    step=ag(a,ag(p,premise))
    return P(dis(p,box(a,box(p,box(a,y)))),step,fusion(p,a,y))
@lru_cache(None)
def T(a,p):
    b=box(a,p)
    y=I(b,p)
    P(dis(b,y))
    long(a,p,y)
    return P(y,ag(a,ag(p,dis(b,y))),fusion(p,a,y))
def short(a,p,y):
    return P(dis(p,box(a,y)),long(a,p,y),T(a,box(p,box(a,y))),T(p,box(a,y)))
@lru_cache(None)
def pos(a,p,y):
    v=I(box(a,p),y)
    P(dis(box(a,p),v))
    return short(a,p,v)
@lru_cache(None)
def mono(a,p,q):
    assert I(p,q) in proof
    h=I(box(a,p),box(a,q))
    P(dis(box(a,h),q),pos(a,p,box(a,q)),I(p,q))
    return P(h,short(a,h,q))
@lru_cache(None)
def dist(a,p,q):
    a0,b0,c0=box(a,p),box(a,I(p,q)),box(a,q)
    u=chain(a0,b0,c0)
    v=chain(b0,a0,c0)
    P(I(v,u))
    P(dis(box(a,u),q),pos(a,p,I(b0,c0)),pos(a,I(p,q),I(a0,c0)),mono(a,v,u))
    return P(u,short(a,u,q))

@lru_cache(None)
def four(a,x):
    t=box(a,x)
    u=box(a,t)
    v=I(t,u)
    P(dis(box(a,v),x),pos(a,x,u))
    T(v,t)
    return P(v,long(a,v,x),mono(a,box(v,t),t))
@lru_cache(None)
def guarded(a,b,x):
    # b is a numerical label and the formula input of fusion.
    y=dis(box(a,b),x)
    P(I(x,y))
    mono(b,x,y)
    mono(a,box(b,x),box(b,y))
    return R(I(neg(b),pre(a,b,x)),abs0=(
        I(box(a,box(b,x)),box(a,box(b,y))),fusion(b,a,x),T(a,box(b,box(a,x)))))
def rt(a,p):return R(I(box(a,p),p),abs0=(T(a,p),))
def rfour(a,x):return R(stable(a,box(a,x)),abs0=(four(a,x),))
def counit(a,x):return R(I(dia(a,box(a,x)),x),abs0=(pos(a,x,F),))
def unit(a,x):return R(I(x,box(a,dia(a,x))),abs0=(pos(a,neg(x),F),))
def rd(a,x,y):return R(chain(box(a,x),box(a,I(x,y)),box(a,y)),abs0=(dist(a,x,y),))
basic=set()
ctrl={}
# Every admitted nonbasic label k stores a control ctrl[k]=t witnessing <>t ¬k.
def control(n):
    t=I(box(n,0),F)
    if t not in basic:
        basic.add(t)
        P(I(t,F),ag(n,0))
        P(I(F,t))
        R(neg(t),abs0=(I(t,F),))
    return t
def bare_rg(a,x):
    assert rel(x) in proof
    assert I(F,a) in proof
    P(dis(box(0,a),x),rel(x),four(0,1),mono(0,F,a))
    T(0,x)
    return P(dis(a,box(a,x)),long(0,a,x),T(0,box(a,box(0,x))),mono(a,box(0,x),x))

def rg(a,x):
    if rel(box(a,x)) in proof:return box(a,x)
    if a in basic:
        return R(box(a,x),abs0=(bare_rg(a,x),I(a,F)))
    t=ctrl[a]
    u=rg(t,x)
    goal=box(a,x)
    R(I(neg(a),box(t,goal)),guarded(a,t,x),neg(t),abs0=(bare_rg(a,u),))
    return R(goal,dmon(t,neg(a),box(t,goal)),dia(t,neg(a)),counit(t,goal))
def rmon(a,x,y):
    return R(I(box(a,x),box(a,y)),rg(a,I(x,y)),rd(a,x,y))
def dmon(a,x,y):
    R(I(neg(y),neg(x)),I(x,y))
    return R(I(dia(a,x),dia(a,y)),rmon(a,neg(y),neg(x)))
def adj(a,x,y):
    return R(I(x,box(a,y)),unit(a,x),rmon(a,dia(a,x),y))
def lift(a,y,*xs):
    """[a]x1 -> ... -> [a]xn -> [a]y, given x1 -> ... -> xn -> y."""
    h=chain(*xs,y)
    deps=[rg(a,h)]
    for x in xs:
        h=terms[h][2]
        deps.append(rd(a,x,h))
    return R(chain(*(box(a,x)for x in xs),box(a,y)),*deps)

@lru_cache(None)
def swap(a,b,x):
    target=pre(a,b,x)
    if a==b:return R(target)
    if b in basic:return R(target,guarded(a,b,x),neg(b))
    if a in basic:
        y=box(a,box(b,x))
        # <>a<>b y -> <>b<>a y via [b][a]¬y -> [a][b]¬y.
        R(I(neg(dia(a,y)),box(a,neg(y))))
        R(I(box(b,neg(y)),neg(dia(b,y))))
        v=dia(a,dia(b,y))
        R(I(v,dia(b,dia(a,y))),
          rmon(b,neg(dia(a,y)),box(a,neg(y))),
          swap(b,a,neg(y)),
          rmon(a,box(b,neg(y)),neg(dia(b,y))))
        counit(a,box(b,x))
        R(I(v,x),I(v,dia(b,dia(a,y))),dmon(b,dia(a,y),box(a,x)),counit(b,x))
        adj(a,dia(b,y),x)
        return adj(b,y,box(a,x))
    t=ctrl[b]
    stab(t,target)
    guarded(a,b,x)
    return discharge(t,neg(b),target)

def discharge(a,guard,goal,*deps):
    if deps:R(I(guard,goal),*deps)
    R(I(guard,box(a,goal)),I(guard,goal),stab(a,goal))
    return R(goal,dia(a,guard),dmon(a,guard,box(a,goal)),counit(a,goal))
def remove(guards,goal,*deps):
    """Lift independently movable guards away, last guard discharged first."""
    work=[*guards]
    R(chain(*(g for a,g in reversed(work)),goal),*deps)
    while work:
        a,g=work.pop()
        goal1=chain(*(u for b,u in reversed(work)),goal)
        discharge(a,g,goal1)
    return goal
def stable_neg(a,x):
    stab(a,x)
    R(I(dia(a,x),x),dmon(a,x,box(a,x)),counit(a,x))
    return R(stable(a,neg(x)),I(dia(a,x),x))
def stab(a,x):
    """Proof of relative x→[a]x. Masked atoms register their own proofs."""
    target=stable(a,x)
    if rel(target) in proof:return target
    if x==F:return R(target)
    if x==0:return R(target,rg(a,R(0,abs0=(0,))))
    tag,p,q=terms[x]
    if tag=='I':
        if q==F:return stable_neg(a,p)
        R(I(neg(p),x))
        R(I(q,x))
        return R(target,stable_neg(a,p),stab(a,q),rmon(a,neg(p),x),rmon(a,q,x))
    if tag=='Q':
        if a==p:return rfour(a,q)
        if terms[q][0]=='I':
            _,g,w=terms[q]
            if ctrl.get(g)==p and terms[w][0]=='M' and terms[w][2]==g:
                return mask_st(a,terms[w][1],g)
        stab(a,q)
        return R(target,rmon(p,q,box(a,q)),swap(p,a,q))
    assert tag=='M'
    if x in bits:
        return st_bit(a,p)
    raise ValueError("unproved stability at "+display(a)+" of "+display(x))

def across(a,y,*xs,proofs=()):
    """Derive x1 ... xn -> [a]y via stabilities of all premises."""
    R(chain(*xs,y),*proofs)
    return R(chain(*xs,box(a,y)),*(stab(a,x)for x in xs),lift(a,y,*xs))

def diamond_move(a,x,y,*fixed,proofs=()):
    """Infer fixed -> <>a x -> <>a y when fixed is stable at a."""
    p=chain(*fixed,x,y)
    R(p,*proofs)
    R(chain(*fixed,neg(y),neg(x)),p)
    return R(chain(*fixed,dia(a,x),dia(a,y)),*(stab(a,t)for t in fixed),
             lift(a,neg(x),*fixed,neg(y)))

def project(a,x,y,*fixed,proofs=()):
    """As above but result is stable, so get y outside <>a."""
    pp=chain(*fixed,x,box(a,y))
    R(pp,stab(a,y),*proofs)
    return R(chain(*fixed,dia(a,x),y),diamond_move(a,x,box(a,y),*fixed,proofs=(pp,)),counit(a,y))
def point_intro(a,x):
    return R(I(x,dia(a,x)),rt(a,neg(x)))
def fields(o,d,h):
    g=gate(o,d,h)
    l=terms_at(g,1,2,2,1,2)
    pp=terms_at(g,1,2,2,2,1)
    return g,l,pp

@lru_cache(None)
def raw(o,d,h):
    g,l,pp=fields(o,d,h)
    boxbody=terms_at(g,1,2,2)
    body=both(box(d,l),pp,neg(o))
    R(I(neg(body),boxbody))
    R(chain(d,neg(o),dia(o,body)),rmon(o,neg(body),boxbody),abs0=(g,))
    return body,l,pp
def xbit(t):return M(t,0)
bits=set()
def bit_init(t,t2):
    assert t!=t2 and t in basic and t2 in basic
    x=xbit(t)
    bits.add(x)
    # The diagonal and point, both on row zero.
    R(0,abs0=(0,))
    for h,goal in ((0,x),(t2,neg(x))):
        body,l,pp=raw(t,0,h)
        extra=R(box(t,0),abs0=(ag(t,0),)) if h==0 else neg(t2)
        R(I(body,goal),rt(0,l),rt(t,h),extra,0)
        R(dia(t,goal),dmon(t,body,goal),chain(0,neg(t),dia(t,body)),0,neg(t))
def st_bit(a,s):
    x=xbit(s)
    assert x in bits and a!=s
    g=gate(a,0,s)
    if a in basic:
        return R(stable(a,x),0,neg(a),abs0=(g,))
    t=ctrl[a]
    d=xbit(t)
    R(I(d,stable(a,x)),I(d,neg(a)),0,abs0=(g,))
    if t==s:return R(stable(a,x),I(d,stable(a,x)))
    return discharge(t,d,stable(a,x))
def admit(t,k):
    x=xbit(t)
    assert t in basic and k not in basic
    P(I(F,k))
    R(I(x,neg(k)))
    R(dia(t,neg(k)),dmon(t,x,neg(k)),dia(t,x))
    ctrl[k]=t
    return k

def mask(a,q):
    t=ctrl[q]
    return box(t,I(q,M(a,q)))
def inc(a,q):return neg(mask(a,q))
@lru_cache(None)
def mask_eq(a,q):
    t=ctrl[q]
    x=M(a,q)
    k=I(q,x)
    R(I(x,k))
    return R(chain(q,eq(x,mask(a,q))),rt(t,k),rmon(t,x,k),neg(t),
             abs0=(gate(t,q,a),))
@lru_cache(None)
def mask_st(b,a,q):
    assert b!=q and a!=b and q!=a
    t=ctrl[q]
    x=M(a,q)
    k=I(q,x)
    y=mask(a,q)
    if b==t:return rfour(t,k)
    if b in basic:
        R(I(x,k))
        R(I(neg(q),k))
        R(stable(b,k),neg(b),stable_neg(b,q),rmon(b,x,k),rmon(b,neg(q),k),
          abs0=(gate(b,q,a),))
        return R(stable(b,y),rmon(t,k,box(b,k)),swap(t,b,k))
    s=ctrl[b]
    assert s!=t
    m=mask_eq(a,q)
    R(chain(q,x,y),m)
    h=lift(b,y,q,x)
    goal=stable(b,y)
    R(chain(neg(b),q,goal),m,stab(b,q),h,abs0=(gate(b,q,a),))
    # Avoid unfolding mask at controls: its conditional guard is active only on q.
    mask_st(s,a,q)
    mask_st(t,a,q)
    discharge(s,neg(b),I(q,goal))
    return discharge(t,q,goal)

def setup_atom(a,q,names):
    mask_eq(a,q)
    for t in sorted(basic):mask_st(t,a,q)
    for x in names:
        if x!=a and x!=q:mask_st(x,a,q)

def make_names(n):
    global basics
    ns=[0]
    for i in range(n):
        ns.append(box(0,ns[-1]))
    basics=[control(h)for h in ns]
    for i,x in enumerate(basics):
        bit_init(x,basics[i-1])
    return [admit(t,neg(xbit(t))) for t in basics[:-1]]

# ---------- exact witnesses from the original G ----------
def rowrule(q,guards,l,target,*deps):
    R(chain(*guards,l,target),*deps)
    return R(chain(*guards,box(q,l),box(q,target)),lift(q,target,*guards,l),
             *(stab(q,g)for g in guards))

def use_gate(o,q,h,pairs,newgoal,*deps):
    gs=[g for t,g in pairs]
    body,l,pp=raw(o,q,h)
    imp=chain(q,neg(o),dia(o,body))
    steps=diamond_move(o,body,newgoal,*gs,proofs=deps)
    return remove(pairs,dia(o,newgoal),steps,imp,*deps)

@lru_cache(None)
def blank(o,q):
    body,l,pp=raw(o,q,q)
    pairs=[(ctrl[q],q),(ctrl[o],neg(o))]
    y=neg(inc(o,q))
    row=rowrule(q,[q,neg(o)],l,y,mask_eq(o,q),stab(o,q))
    return use_gate(o,q,q,pairs,box(q,y),row)

def copy_atom(a,o,q):
    return box(q,eq(inc(a,q),inc(o,q)))
def row_cmp(a,o,q,psi):
    x,y=inc(a,q),inc(o,q)
    return both(I(x,y),I(y,dis(x,psi)))
def pa_body(a,o,q,psi):
    return both(I(psi,inc(o,q)),box(q,row_cmp(a,o,q,psi)))

@lru_cache(None)
def pointed(a,o,q,psi):
    t=basics[-1]
    e=xbit(t)
    k=admit(t,neg(I(neg(e),psi)))
    assert len({t,ctrl[a],ctrl[q],ctrl[o]})==4
    # Exact copy of a at k when the source's formula holds.
    body,l,pp=raw(k,q,a)
    eqr=copy_atom(a,k,q)
    row=rowrule(q,[q,e,a],l,terms[eqr][2],mask_eq(a,q),mask_eq(k,q),
                stab(k,a),I(e,neg(k)))
    copy=use_gate(k,q,a,[(ctrl[q],q),(t,e),(ctrl[a],a)],eqr,row,I(e,neg(k)))
    # Independently enable the selector on k, then install the new point.
    body,l,pp=raw(o,q,k)
    kbody=pa_body(k,o,q,psi)
    R(chain(neg(e),neg(psi),k))
    lifts=across(o,k,neg(e),neg(psi),proofs=(chain(neg(e),neg(psi),k),))
    row=rowrule(q,[q,neg(e),neg(o)],l,row_cmp(k,o,q,psi),
                mask_eq(o,q),mask_eq(k,q),rt(o,k),lifts)
    insert=use_gate(o,q,k,[(ctrl[q],q),(ctrl[o],neg(o)),(t,neg(e))],kbody,
                    row,rt(o,k),mask_eq(o,q))
    # Compose only after both controls have been discharged.
    out=pa_body(a,o,q,psi)
    r0,r1,r2=terms[eqr][2],row_cmp(k,o,q,psi),row_cmp(a,o,q,psi)
    R(chain(r0,r1,r2))
    change=diamond_move(o,kbody,out,eqr,proofs=(lift(q,r2,r0,r1),))
    eliminate=project(k,eqr,dia(o,out),proofs=(insert,change))
    return R(dia(o,out),copy,eliminate)

@lru_cache(None)
def copy(a,o,q):
    if a==o:
        x=inc(a,q)
        r=rg(q,R(eq(x,x)))
        return R(dia(o,r),point_intro(o,r),r)
    row=row_cmp(a,o,q,F)
    e=copy_atom(a,o,q)
    R(I(row,terms[e][2]))
    b=pa_body(a,o,q,F)
    R(I(b,e),rmon(q,row,terms[e][2]))
    return R(dia(o,e),pointed(a,o,q,F),dmon(o,b,e))

# Optional compact mode. Named proof templates are first derived on *formal*
# inputs from zero, fusion, GEN and positive consequence only. No template
# uses a guarded leaf. Constructors in label position are substituted as well.
templates={}
formula_vars=[]
def make_templates():
    global T,four,dist,guarded,unit,counit,bare_rg
    assert len(proof)==1 and not templates
    for i in range(3):
        formula_vars.append(len(terms))
        terms.append(('var',i))
    a,x,y=formula_vars
    registry=[('T',T,2),('four',four,2),('dist',dist,3),('guarded',guarded,3),
              ('unit',unit,2),('counit',counit,2)]
    relative_templates={'guarded','unit','counit'}
    for na,f,n in registry:
        z=f(*formula_vars[:n])
        templates[na]=(n,(),rel(z) if na in relative_templates else z)
    prems=(I(F,a),rel(x))
    for z in prems:put(z,'hyp')
    templates['bare_rg']=(2,prems,bare_rg(a,x))
    def subst(f,args):
        if f<3:return f
        d=terms[f]
        if d[0]=='var':return args[d[1]]
        return node(d[0],subst(d[1],args),subst(d[2],args))
    def instance(na):
        n,parents,last=templates[na]
        @lru_cache(None)
        def use(*args):
            assert len(args)==n
            assert all(subst(p,args) in proof for p in parents)
            v=put(subst(last,args),'D',na,*args)
            return terms[v][2] if na in relative_templates else v
        return use
    for na in templates:globals()[na]=instance(na)

# ---------- verification of the two AS axioms ----------
def equal(x,y):
    return copy_atom(x,y,V)
def rep(x):
    cell=inc(V,U)
    return both(dia(U,cell),box(U,I(cell,equal(U,x))))
def core(x,y):
    return both(rep(x),inc(y,V))
def member(x,y):
    return dia(V,core(x,y))
def in_eq(x,y):
    return terms[equal(x,y)][2]
@lru_cache(None)
def refl(x):
    return rg(V,R(in_eq(x,x)))
@lru_cache(None)
def symm(x,y):
    R(I(in_eq(x,y),in_eq(y,x)))
    return rmon(V,in_eq(x,y),in_eq(y,x))
@lru_cache(None)
def trans(x,y,z):
    R(chain(in_eq(x,y),in_eq(y,z),in_eq(x,z)))
    return lift(V,in_eq(x,z),in_eq(x,y),in_eq(y,z))

@lru_cache(None)
def representative(x,s):
    assert x!=s
    w=equal(U,x)
    m=box(U,neg(inc(s,U)))
    e=blank(s,U)
    c=R(dia(U,w),copy(x,U,V),symm(x,U),dmon(U,equal(x,U),w))
    choice=pointed(s,V,U,w)
    g=pa_body(s,V,U,w)
    row=row_cmp(s,V,U,w)
    u=inc(V,U)
    R(chain(neg(inc(s,U)),row,I(u,w)))
    transport=lift(U,I(u,w),neg(inc(s,U)),row)
    event=diamond_move(V,g,rep(x),m,w,proofs=(point_intro(U,u),transport))
    goal=dia(V,rep(x))
    over_m=project(s,m,goal,w,proofs=(event,choice))
    over_w=project(U,w,goal,proofs=(over_m,e))
    return R(goal,over_w,c)
@lru_cache(None)
def unique(x,y):
    p=inc(V,U)
    u1=rt(U,I(p,equal(U,x)))
    u2=rt(U,I(p,equal(U,y)))
    e=equal(x,y)
    xfer=project(U,p,e,rep(x),rep(y),proofs=(u1,u2,symm(U,x),trans(x,U,y)))
    return R(chain(rep(x),rep(y),e),xfer)

@lru_cache(None)
def rep_move(x,y):
    p=inc(V,U)
    u1=I(p,equal(U,x))
    u2=I(p,equal(U,y))
    e=equal(x,y)
    R(chain(e,u1,u2),trans(U,x,y))
    return R(chain(e,rep(x),rep(y)),lift(U,u2,e,u1),stab(U,e))
@lru_cache(None)
def left(x,y,z):
    return diamond_move(V,core(x,z),core(y,z),equal(x,y),proofs=(rep_move(x,y),))
@lru_cache(None)
def right(x,y,z):
    return diamond_move(V,core(z,x),core(z,y),equal(x,y),proofs=(rt(V,in_eq(x,y)),))

def null(x,t):
    assert x!=t
    cell=inc(x,V)
    m=box(V,neg(cell))
    R(I(neg(cell),neg(core(t,x))))
    nt=neg(member(t,x))
    across(t,nt,m,proofs=(rmon(V,neg(cell),neg(core(t,x))),))
    return R(dia(x,box(t,nt)),blank(x,V),dmon(x,m,box(t,nt)))

def adjunction(a,p,o,t):
    assert len({a,p,o,t,V,U})==6
    psi=rep(p)
    body=pa_body(a,o,V,psi)
    new=core(t,o)
    old=core(t,a)
    m=member(p,o)
    goal=eq(member(t,o),dis(member(t,a),equal(t,p)))
    selection=pointed(a,o,V,psi)
    witness=representative(p,a)
    row=row_cmp(a,o,V,psi)
    cmp=box(V,row)
    inst=rt(V,row)
    lower=diamond_move(V,old,new,cmp,proofs=(inst,))
    upper=project(V,new,dis(member(t,a),equal(t,p)),
                  cmp,proofs=(inst,unique(t,p),point_intro(V,old)))
    all_rows=across(t,goal,cmp,m,proofs=(lower,upper,symm(t,p),left(p,t,o)))
    under=diamond_move(o,body,box(t,goal),psi,proofs=(all_rows,point_intro(V,core(p,o))))
    obj=dia(o,box(t,goal))
    close=project(V,psi,obj,proofs=(under,selection))
    return rg(a,rg(p,R(obj,witness,close)))

def nested_UI(x,y,t):
    # Ordinary universal instantiation through a second binder with renaming.
    e=equal(t,x)
    src=member(x,y)
    dst=member(t,y)
    R(chain(e,src,dst),symm(t,x),left(x,t,y))
    M=box(x,box(y,src))
    Y=box(y,dst)
    move=lift(y,dst,e,src)
    el=project(x,e,Y,M,proofs=(move,stab(y,e),rt(x,box(y,src))))
    return R(I(M,Y),copy(t,x,V),el)

def run_examples():
    global V,U,names
    make_templates()
    names=make_names(6)
    V,U,x,y,o,t=names
    goals={
        'refl':refl(x),
        'symmetry':symm(x,y),
        'transitivity':trans(x,y,t),
        'member_arg1':left(x,y,t),
        'member_arg2':right(x,y,t),
        'unique':unique(x,y),
        'copy':copy(x,y,V),
        'rep':representative(y,x),
        'null':null(x,t),
        'adjunction':adjunction(x,y,o,t),
        'nested_UI':nested_UI(x,y,t),
    }
    print('dag',len(terms),'steps',len(proof),Counter(v[0] for v in proof.values()))
    assert all(rel(expr) in proof for expr in goals.values())
    return goals

def record(word):
    global gg
    A.sufficiency(word)
    gg=A.structural(word)
    goals=run_examples()
    return {'word':word,'terms':terms,'templates':templates,
            'steps':list(proof.items()),'names':names,
            'goals':{k:rel(v)for k,v in goals.items()}}

if __name__=='__main__':
    word=(Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name('gate147.txt')).read_text().strip()
    r=record(word)
    if len(sys.argv)>2:
        Path(sys.argv[2]).write_bytes((json.dumps(r,separators=(',',':'))+'\n').encode('ascii'))
    import check_certificate
    print(check_certificate.verify(r))
