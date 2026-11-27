"""Finite de Bruijn Hilbert grammar for ordinary EFA with binary power."""
from dataclasses import dataclass

@dataclass(frozen=True)
class Pair:
    l: object
    r: object

O=0
P=Pair
def N(x):return P(O,x)
def atom(i):
    if i==0:return O
    if i%2:return P(O,atom((i-1)//2))
    return P(P(O,O),atom((i-2)//2))
def tup(xs):
    if not xs:return O
    if len(xs)==1:return xs[0]
    return P(xs[0],tup(xs[1:]))
names=('Zero Succ Add Mul Pow Var Bot Eq Lt Imp All Shift Plug Keep Under Nat '
       'Term Form Bounded ShiftT Eval ActT ActF D').split()
def C(name,*xs):return P(atom(names.index(name)+1),tup(xs))
def constructor(name):return lambda *xs:C(name,*xs)
(Z,S,Add,Mul,Pow,V,Bot,Eq,Lt,Im,All,Sh,Pl,Ke,Un,Nat,T,F,Bd,St,Ev,At,Af,D)=map(constructor,names)
zero=Z();false=Bot()
def neg(a):return Im(a,false)
def conj(a,b):return neg(Im(a,neg(b)))
def iff(a,b):return conj(Im(a,b),Im(b,a))
def ex(a):return neg(All(neg(a)))
rules=[]
def rule(name,head,*premises):rules.append((name,head,list(premises)))
a,b,c,d,e,f,g,h,i,j,k,m,n,p,q,r,t,u,v,w,x,y,z='a b c d e f g h i j k m n p q r t u v w x y z'.split()
rule('nat-zero',Nat(O))
rule('nat-succ',Nat(N(n)),Nat(n))
rule('term-zero',T(zero))
rule('term-var',T(V(i)),Nat(i))
rule('term-succ',T(S(t)),T(t))
for name,op in [('add',Add),('mul',Mul),('pow',Pow)]:
    rule('term-'+name,T(op(t,u)),T(t),T(u))
rule('form-bot',F(false))
rule('form-eq',F(Eq(t,u)),T(t),T(u))
rule('form-lt',F(Lt(t,u)),T(t),T(u))
rule('form-imp',F(Im(a,b)),F(a),F(b))
rule('form-all',F(All(a)),F(a))
rule('bounded-bot',Bd(false))
rule('bounded-eq',Bd(Eq(t,u)),T(t),T(u))
rule('bounded-lt',Bd(Lt(t,u)),T(t),T(u))
rule('bounded-imp',Bd(Im(a,b)),Bd(a),Bd(b))
# A shifted outer term has no occurrence of the newly bound variable 0.
rule('bounded-all',Bd(All(Im(Lt(V(O),u),a))),T(t),St(t,u),Bd(a))
rule('shift-zero',St(zero,zero))
rule('shift-var',St(V(i),V(N(i))))
rule('shift-succ',St(S(t),S(u)),St(t,u))
for name,op in [('add',Add),('mul',Mul),('pow',Pow)]:
    rule('shift-'+name,St(op(t,u),op(v,w)),St(t,v),St(u,w))
rule('eval-shift',Ev(Sh(),i,V(N(i))))
rule('eval-plug-zero',Ev(Pl(t),O,t))
rule('eval-plug-succ',Ev(Pl(t),N(i),V(i)))
rule('eval-keep-zero',Ev(Ke(t),O,t))
rule('eval-keep-succ',Ev(Ke(t),N(i),V(N(i))))
rule('eval-under-zero',Ev(Un(e),O,V(O)))
rule('eval-under-succ',Ev(Un(e),N(i),u),Ev(e,i,t),St(t,u))
rule('action-zero',At(e,zero,zero))
rule('action-var',At(e,V(i),t),Ev(e,i,t))
rule('action-succ',At(e,S(t),S(u)),At(e,t,u))
for name,op in [('add',Add),('mul',Mul),('pow',Pow)]:
    rule('action-'+name,At(e,op(t,u),op(v,w)),At(e,t,v),At(e,u,w))
rule('actionf-bot',Af(e,false,false))
rule('actionf-eq',Af(e,Eq(t,u),Eq(v,w)),At(e,t,v),At(e,u,w))
rule('actionf-lt',Af(e,Lt(t,u),Lt(v,w)),At(e,t,v),At(e,u,w))
rule('actionf-imp',Af(e,Im(a,b),Im(c,d)),Af(e,a,c),Af(e,b,d))
rule('actionf-all',Af(e,All(a),All(b)),Af(Un(e),a,b))
rule('hilbert-K',D(Im(a,Im(b,a))),F(a),F(b))
rule('hilbert-S',D(Im(Im(a,Im(b,c)),Im(Im(a,b),Im(a,c)))),F(a),F(b),F(c))
rule('hilbert-DNE',D(Im(neg(neg(a)),a)),F(a))
rule('forall-elim',D(Im(All(a),b)),F(a),T(t),Af(Pl(t),a,b))
rule('forall-dist',D(Im(All(Im(c,b)),Im(a,All(b)))),F(a),F(b),Af(Sh(),a,c))
rule('eq-refl',D(Eq(t,t)),T(t))
rule('eq-subst',D(Im(Eq(t,u),Im(b,c))),T(t),T(u),F(a),Af(Pl(t),a,b),Af(Pl(u),a,c))
rule('succ-nonzero',D(neg(Eq(S(t),zero))),T(t))
rule('succ-inj',D(Im(Eq(S(t),S(u)),Eq(t,u))),T(t),T(u))
rule('add-zero',D(Eq(Add(t,zero),t)),T(t))
rule('add-succ',D(Eq(Add(t,S(u)),S(Add(t,u)))),T(t),T(u))
rule('mul-zero',D(Eq(Mul(t,zero),zero)),T(t))
rule('mul-succ',D(Eq(Mul(t,S(u)),Add(Mul(t,u),t))),T(t),T(u))
rule('pow-zero',D(Eq(Pow(t,zero),S(zero))),T(t))
rule('pow-succ',D(Eq(Pow(t,S(u)),Mul(Pow(t,u),t))),T(t),T(u))
rule('order-definition',D(iff(Lt(t,u),ex(Eq(Add(v,S(V(O))),w)))),T(t),T(u),St(t,v),St(u,w))
rule('bounded-induction',D(Im(b,Im(All(Im(a,c)),All(a)))),Bd(a),Af(Pl(zero),a,b),Af(Ke(S(V(O))),a,c))
rule('modus-ponens',D(b),D(a),D(Im(a,b)))
rule('generalize',D(All(a)),D(a))
def variables(*trees):
    out=[]
    def walk(x):
        if isinstance(x,str):
            if x not in out:out.append(x)
        elif isinstance(x,Pair):walk(x.l);walk(x.r)
    for tree in trees:walk(tree)
    return out
def length(x):
    return 1+length(x.l)+length(x.r) if isinstance(x,Pair) else 1
