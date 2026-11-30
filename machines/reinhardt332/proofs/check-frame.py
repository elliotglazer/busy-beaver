"""Check the local numerical proof under its frame using donor-style inference.

Every box operation below is distribution, global generalization, explicit
vacuity, or the donor's existsElim. No instantiation/substitution rule is used.
"""
from dataclasses import dataclass
from itertools import product

def T(op,*args):return (op,*args)
def A(x,f):return T('all',x,f)
def I(a,b):return T('imp',a,b)
def M(x,y):return T('mem',x,y)
def E(x,y):return T('eq',x,y)
F=('false',)
def N(a):return I(a,F)
def Ex(x,a):return N(A(x,N(a)))
def support(f):
    if f==F:return set()
    if f[0]=='mem':return set(f[1:])
    if f[0]=='imp':return support(f[1])|support(f[2])
    if f[0]=='all':return {f[1]}|support(f[2])
    raise ValueError('Primitive eq has no unguarded spare-label axiom in this verifier')
@dataclass(frozen=True)
class Judgement:
    assumptions:frozenset
    result:tuple
def hyp(f):return Judgement(frozenset([f]),f)
def theorem(f):return Judgement(frozenset(),f)
def prop(f,*inputs):
    def atoms(q):
        if q==F:return set()
        if q[0]=='imp':return atoms(q[1])|atoms(q[2])
        return {q}
    def val(q,s):return False if q==F else (not val(q[1],s) or val(q[2],s)) if q[0]=='imp' else s[q]
    keys=set.union(atoms(f),*(atoms(i.result) for i in inputs))
    for bits in product((False,True),repeat=len(keys)):
        s=dict(zip(keys,bits))
        assert not all(val(i.result,s) for i in inputs) or val(f,s)
    return Judgement(frozenset().union(*(i.assumptions for i in inputs)),f)
def discharge(f,j):return Judgement(j.assumptions-{f},I(f,j.result))
def gen(x,j):
    assert all(x not in support(a) for a in j.assumptions)
    return Judgement(j.assumptions,A(x,j.result))
def lift(x,local,*provided):
    for boxed in reversed(provided):
        assert boxed.result[:2]==('all',x)
        local=discharge(boxed.result[2],local)
    assert not local.assumptions
    out=gen(x,local)
    for item in provided:
        lhs,rhs=out.result[2][1:]
        assert out.result[2][0]=='imp' and item.result==A(x,lhs)
        out=Judgement(out.assumptions|item.assumptions,A(x,rhs))
    return out
def exists_elim(x,point,witness):
    assert point.result[:2]==('all',x) and point.result[2][0]=='imp'
    _,a,goal=point.result[2]
    assert witness.result==Ex(x,a) and x not in support(goal)
    return Judgement(point.assumptions|witness.assumptions,goal)
def witness(source,target):return theorem(Ex(target,E(source,target)))
def forward(arrow,member,side):
    _,a,b=arrow.result
    _,c,d=member.result
    assert arrow.result[0]=='eq' and member.result[0]=='mem'
    if side==0:assert a==c; result=M(b,d)
    else:assert a==d; result=M(c,b)
    return Judgement(arrow.assumptions|member.assumptions,result)
def sym(j):
    assert j.result[0]=='eq'
    return Judgement(j.assumptions,E(j.result[2],j.result[1]))

def numeral(f):
    if f==F:return 1
    op,x,y=f
    if op=='imp':x,y=numeral(x),numeral(y)
    elif op=='all':x,y=numeral(y),x
    else:assert op in ('eq','mem')
    pair=(x+y)*(x+y+1)//2+y
    return 4*pair+{'imp':0,'mem':1,'all':2,'eq':3}[op]
q,p,anchor=4,7,1
truth=I(M(q,q),M(q,q));absurd=I(truth,F)
t,u=numeral(truth),numeral(absurd)
Rplus,Rminus=M(q,t),N(M(q,u))
r,s=numeral(Rplus),numeral(Rminus)
assert len({0,1,2,3,4,7,17,19,t,u,r,s})==12
H=hyp(A(p,E(p,anchor)))
def move_known(source,container):
    a=M(source,container); dest=M(anchor,container)
    z=forward(hyp(E(source,p)),hyp(a),0)
    zz=forward(hyp(E(p,anchor)),z,0)
    box=lift(p,discharge(E(source,p),zz),gen(p,hyp(a)),H)
    return exists_elim(p,box,witness(source,p))
r1=move_known(t,r);s1=move_known(u,s)
positive=hyp(A(t,I(M(t,r),M(q,t))))
negative=hyp(A(u,I(M(u,s),N(M(q,u)))))

# For a fixed t with M(t,s) and M(q,t), its outgoing u-copy contradicts F-.
edge=hyp(E(t,u)); uts=forward(edge,hyp(M(t,s)),0); qtu=forward(edge,hyp(M(q,t)),1)
npoint=prop(F,hyp(negative.result[2]),uts,qtu)
nbox=lift(u,discharge(edge.result,npoint),negative,gen(u,hyp(M(t,s))),gen(u,hyp(M(q,t))))
inner=exists_elim(u,nbox,witness(t,u))
# Instantiate this derived implication under t by pointwise modus ponens.
inner=discharge(M(t,s),discharge(M(q,t),inner))
edge=hyp(E(anchor,t)); rt=forward(edge,hyp(M(anchor,r)),0); st=forward(edge,hyp(M(anchor,s)),0)
point=prop(F,hyp(inner.result),hyp(positive.result[2]),rt,st)
box=lift(t,discharge(edge.result,point),gen(t,inner),positive,gen(t,hyp(M(anchor,r))),gen(t,hyp(M(anchor,s))))
end=exists_elim(t,box,witness(anchor,t))
def cut(j,source):
    assert source.result in j.assumptions
    return Judgement((j.assumptions-{source.result})|source.assumptions,j.result)
end=cut(cut(end,r1),s1)
assert discharge(H.result,end)==Judgement(frozenset([M(t,r),M(u,s),positive.result,negative.result]),N(H.result))

# For the symmetric two-hull frame, fixed column q separates t and u.
moved=forward(hyp(E(p,anchor)),forward(hyp(E(t,p)),hyp(M(q,t)),1),1)
box=lift(p,discharge(E(t,p),moved),H,gen(p,hyp(M(q,t))))
arrive=exists_elim(p,box,witness(t,p))
ret=forward(sym(hyp(E(u,p))),forward(sym(hyp(E(p,anchor))),hyp(M(q,anchor)),1),1)
box=lift(p,discharge(E(u,p),ret),H,gen(p,hyp(M(q,anchor))))
out=cut(exists_elim(p,box,witness(u,p)),arrive)
end=prop(F,out,hyp(N(M(q,u))))
assert discharge(H.result,end)==Judgement(frozenset([M(q,t),N(M(q,u))]),N(H.result))
def hull_elim(j,relation,h,beta):
    k=numeral(relation)
    assert k!=h and k!=beta and beta not in support(relation)
    seed=I(relation,M(h,k)); classification=A(h,I(M(h,k),relation))
    remainder=j.assumptions-{seed,classification}
    assert all(k not in support(a) for a in remainder|{j.result})
    return Judgement(remainder,j.result)

def discharge_frame(case):
    # The premise of this meta-inference is any downstream frame-local
    # refutation. The native hull rule must remove every one of its assumptions.
    start=I(truth,M(q,t));pt=prop(M(q,t),hyp(start))
    z=17; ufilter=A(z,I(M(z,u),absurd)); edge=hyp(E(q,z))
    z_in_u=forward(edge,hyp(M(q,u)),0)
    null=prop(F,z_in_u,hyp(ufilter[2]))
    boxed=lift(z,discharge(edge.result,null),hyp(ufilter),gen(z,hyp(M(q,u))))
    nu=discharge(M(q,u),exists_elim(z,boxed,witness(q,z)))
    if case=='symmetric':
        result=Judgement(frozenset([pt.result,nu.result]),F)
    else:
        result=Judgement(frozenset([M(t,r),M(u,s),positive.result,negative.result]),F)
        plus_seed=I(Rplus,M(t,r)); minus_seed=I(Rminus,M(u,s))
        result=cut(result,prop(M(t,r),hyp(plus_seed),hyp(Rplus)))
        result=cut(result,prop(M(u,s),hyp(minus_seed),hyp(Rminus)))
        result=hull_elim(result,Rminus,u,19)
        result=hull_elim(result,Rplus,t,19)
    result=cut(cut(result,nu),pt)
    result=hull_elim(result,absurd,z,19)
    result=hull_elim(result,truth,q,19)
    assert result==theorem(F)
for variant in ('symmetric','asymmetric'):discharge_frame(variant)
print('Both guard proofs and both frame-refutation discharge templates passed.')
