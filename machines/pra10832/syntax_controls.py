"""Witness-level tests of the rule syntax, independent of the tape compilers."""
from dataclasses import dataclass
from pathlib import Path
import json
import rules as r
from verify import bits,subst
from export_rom import tok

by={n:(i,h,ps) for i,(n,h,ps) in enumerate(r.rules)}
def unify(p,v,e):
    if isinstance(p,str):
        if p in e: assert e[p]==v
        else:e[p]=v
    elif isinstance(p,r.Pair):
        assert isinstance(v,r.Pair)
        unify(p.l,v.l,e);unify(p.r,v.r,e)
    else: assert p==v
@dataclass
class Proof:
    head: object
    script: list
    nodes: int
def ax(name,*kids,**env):
    i,h,ps=by[name];assert len(ps)==len(kids)
    for t,k in zip(ps,kids):unify(t,k.head,env)
    vs=r.variables(h,*ps)
    arg=sum([bits(env[v]) for v in vs],[])
    return Proof(subst(h,env),[1]*i+[0]+arg+sum([k.script for k in kids],[]),
                 1+sum(k.nodes for k in kids))
def n(i):
    v=0
    for _ in range(i):v=r.N(v)
    return v
def nat(i):return ax('nat-zero') if not i else ax('nat-succ',nat(i-1))
def tv(i):return ax('term-var',nat(i))
def fe(i,j):return ax('form-eq',tv(i),tv(j))
def lookup(kind,t,level,i):
    if level:
        if not i:return ax('eval-under-zero',e=env(kind,t,level-1))
        pr=lookup(kind,t,level-1,i-1)
        base=image(kind,t,level-1,i-1)
        return ax('eval-under-succ',pr,ax('shift-var',i=n(base)))
    if kind=='shift':return ax('eval-shift',i=n(i))
    return ax('eval-'+kind+('-zero' if not i else '-succ'),t=r.V(n(t)),**({'i':n(i-1)} if i else {}))
def env(kind,t,level):
    base={'plug':r.Pl(r.V(n(t))),'shift':r.Sh(),'keep':r.Ke(r.V(n(t)))}[kind]
    for _ in range(level):base=r.Un(base)
    return base
def image(kind,t,level,i):
    if level:return 0 if not i else image(kind,t,level-1,i-1)+1
    if kind=='shift':return i+1
    if not i:return t
    return i-1 if kind=='plug' else i
def action(kind,t):
    def eq(i,j):
        return ax('actionf-eq',ax('action-var',lookup(kind,t,2,i)),ax('action-var',lookup(kind,t,2,j)))
    return ax('actionf-all',ax('actionf-all',ax('actionf-imp',eq(0,1),eq(2,3))))
def ge(i,j):return r.Eq(r.V(n(i)),r.V(n(j)))
def nested(i,j):return r.All(r.All(r.Im(ge(0,1),ge(i,j))))

def fixtures():
    A=nested(2,3)
    formA=ax('form-all',ax('form-all',ax('form-imp',fe(0,1),fe(2,3))))
    plug=action('plug',1);other=action('plug',0);shift=action('shift',0)
    assert plug.head==r.Af(r.Pl(r.V(n(1))),A,nested(3,2))
    assert other.head==r.Af(r.Pl(r.V(0)),A,nested(2,2))
    assert shift.head==r.Af(r.Sh(),A,nested(3,4))
    eq=ax('eq-subst',tv(1),tv(0),formA,plug,other)
    assert eq.head==r.D(r.Im(ge(1,0),r.Im(nested(3,2),nested(2,2))))
    # Quantifier-free induction's two variable actions differ at old parameters.
    base=ax('actionf-eq',ax('action-var',ax('eval-plug-zero',t=r.zero)),
            ax('action-var',ax('eval-plug-succ',t=r.zero,i=n(1))))
    inc=r.succ(r.V(0))
    step=ax('actionf-eq',ax('action-var',ax('eval-keep-zero',t=inc)),
            ax('action-var',ax('eval-keep-succ',t=inc,i=n(1))))
    ind=ax('qf-induction',ax('qf-eq',tv(0),tv(2)),base,step)
    assert ind.head==r.D(r.Im(r.Eq(r.zero,r.V(n(1))),
                          r.Im(r.All(r.Im(ge(0,2),r.Eq(inc,r.V(n(2))))),r.All(ge(0,2)))))
    g=r.FZ(0);h=r.FZ(n(2))
    fg=ax('fun-zero',nat(0));fh=ax('fun-zero',nat(2))
    empty=ax('terms-nil');functions=ax('funlist-nil',nat(0))
    f0=ax('fun-comp',fg,functions)
    assert f0.head==r.Fun(r.Co(0,g,0),0)
    d0=ax('def-comp',fg,functions,empty,ax('apps-nil',r=0))
    rec0=ax('def-rec-zero',fg,fh,empty)
    rec1=ax('def-rec-succ',fg,fh,tv(0),empty)
    assert rec0.head==r.D(r.Eq(r.A(r.Re(g,h),r.P(r.zero,0)),r.A(g,0)))
    # A shared named proof DAG used with different free-context orders.
    # L1 proves x=x; L2 is K with formulas x=x, y=y; MP yields y=y -> x=x.
    def instance(x,y):
        a=r.Eq(r.V(n(x)),r.V(n(x)));b=r.Eq(r.V(n(y)),r.V(n(y)))
        refl=ax('eq-refl',tv(x));K=ax('hilbert-K',fe(x,x),fe(y,y))
        proof=ax('modus-ponens',refl,K)
        assert proof.head==r.D(r.Im(b,a))
        return proof
    xy=instance(0,1);yx=instance(1,0)
    # Generalize two translated copies, then reuse both in a single MP proof tree.
    gx=ax('generalize',xy);gy=ax('generalize',yx)
    X=r.All(r.Im(ge(1,1),ge(0,0)));Y=r.All(r.Im(ge(0,0),ge(1,1)))
    fX=ax('form-all',ax('form-imp',fe(1,1),fe(0,0)))
    fY=ax('form-all',ax('form-imp',fe(0,0),fe(1,1)))
    both=ax('modus-ponens',gy,ax('modus-ponens',gx,ax('hilbert-K',fX,fY)))
    assert both.head==r.D(X)
    return {'nested-plug':plug,'nested-shift':shift,'arbitrary-equality':eq,'parametric-induction':ind,
            'nullary-fun-comp':f0,'nullary-def-comp':d0,'zero-param-rec-base':rec0,
            'zero-param-rec-step':rec1,'shared-mp-context-permutation':both}

def main():
    xs=fixtures()
    data=[{'name':name,'goal':bits(p.head),'script':p.script,'nodes':p.nodes} for name,p in xs.items()]
    here=Path(__file__).resolve().parent
    (here/'rom'/'fixtures.json').write_text(json.dumps(data,separators=(',',':'))+'\n',encoding='ascii')
    print([(n,p.nodes,len(p.script)) for n,p in xs.items()])
if __name__=='__main__':main()
