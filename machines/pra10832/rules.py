"""Finite free-tree specification of one many-arity Hilbert presentation of PRA."""
from dataclasses import dataclass

@dataclass(frozen=True)
class Pair:
    l: object
    r: object

O = 0
P = Pair
def N(x): return P(O, x)
def atom(i):
    if i == 0: return O
    if i % 2: return P(O, atom((i-1)//2))
    return P(P(O,O),atom((i-2)//2))
def tup(xs):
    if not xs: return O
    if len(xs)==1: return xs[0]
    return P(xs[0],tup(xs[1:]))

names = ('FZero Succ Proj Comp Rec Var App Bot Eq Imp All Shift Plug Keep Under '
         'Nat Less Fun FunList Terms Term Form QF Nth Apps ShiftT ShiftL Eval '
         'ActT ActL ActF D').split()
def C(name,*xs): return P(atom(names.index(name)+1),tup(xs))
def constructor(name): return lambda *xs: C(name,*xs)
(FZ,S,Pr,Co,Re,V,A,Bot,Eq,Im,All,Sh,Pl,Ke,Un,Nat,Lt,Fun,FL,Ts,T,F,Q,
 Nth,Apps,St,Sl,Ev,At,Al,Af,D) = map(constructor,names)
nil=O
false=Bot()
zero=A(FZ(O),nil)
def succ(t): return A(S(),P(t,nil))
def neg(a): return Im(a,false)

rules=[]
def rule(name,head,*premises):
    rules.append((name,head,list(premises)))
a,b,c,d,e,f,g,h,i,j,k,m,n,p,q,r,t,u,v,w,x,y,z='a b c d e f g h i j k m n p q r t u v w x y z'.split()
rule('nat-zero',Nat(O))
rule('nat-succ',Nat(N(n)),Nat(n))
rule('less-zero',Lt(O,N(n)),Nat(n))
rule('less-succ',Lt(N(i),N(k)),Lt(i,k))
rule('fun-zero',Fun(FZ(k),k),Nat(k))
rule('fun-succ',Fun(S(),N(O)))
rule('fun-proj',Fun(Pr(k,i),k),Lt(i,k))
rule('funlist-nil',FL(nil,k,O),Nat(k))
rule('funlist-cons',FL(P(f,r),k,N(m)),Fun(f,k),FL(r,k,m))
rule('fun-comp',Fun(Co(k,g,r),k),Fun(g,m),FL(r,k,m))
rule('fun-rec',Fun(Re(g,h),N(k)),Fun(g,k),Fun(h,N(N(k))))
rule('term-var',T(V(i)),Nat(i))
rule('terms-nil',Ts(nil,O))
rule('terms-cons',Ts(P(t,r),N(k)),T(t),Ts(r,k))
rule('term-app',T(A(f,r)),Fun(f,k),Ts(r,k))
rule('form-bot',F(false))
rule('form-eq',F(Eq(t,u)),T(t),T(u))
rule('form-imp',F(Im(a,b)),F(a),F(b))
rule('form-all',F(All(a)),F(a))
rule('qf-bot',Q(false))
rule('qf-eq',Q(Eq(t,u)),T(t),T(u))
rule('qf-imp',Q(Im(a,b)),Q(a),Q(b))
rule('nth-zero',Nth(P(t,r),O,t))
rule('nth-succ',Nth(P(t,r),N(i),u),Nth(r,i,u))
rule('apps-nil',Apps(nil,r,nil))
rule('apps-cons',Apps(P(f,p),r,P(A(f,r),q)),Apps(p,r,q))
rule('shift-var',St(V(i),V(N(i))))
rule('shift-app',St(A(f,p),A(f,q)),Sl(p,q))
rule('shiftl-nil',Sl(nil,nil))
rule('shiftl-cons',Sl(P(t,p),P(u,q)),St(t,u),Sl(p,q))
rule('eval-shift',Ev(Sh(),i,V(N(i))))
rule('eval-plug-zero',Ev(Pl(t),O,t))
rule('eval-plug-succ',Ev(Pl(t),N(i),V(i)))
rule('eval-keep-zero',Ev(Ke(t),O,t))
rule('eval-keep-succ',Ev(Ke(t),N(i),V(N(i))))
rule('eval-under-zero',Ev(Un(e),O,V(O)))
rule('eval-under-succ',Ev(Un(e),N(i),u),Ev(e,i,t),St(t,u))
rule('action-var',At(e,V(i),t),Ev(e,i,t))
rule('action-app',At(e,A(f,p),A(f,q)),Al(e,p,q))
rule('actionl-nil',Al(e,nil,nil))
rule('actionl-cons',Al(e,P(t,p),P(u,q)),At(e,t,u),Al(e,p,q))
rule('actionf-bot',Af(e,false,false))
rule('actionf-eq',Af(e,Eq(t,u),Eq(v,w)),At(e,t,v),At(e,u,w))
rule('actionf-imp',Af(e,Im(a,b),Im(c,d)),Af(e,a,c),Af(e,b,d))
rule('actionf-all',Af(e,All(a),All(b)),Af(Un(e),a,b))
rule('hilbert-K',D(Im(a,Im(b,a))),F(a),F(b))
rule('hilbert-S',D(Im(Im(a,Im(b,c)),Im(Im(a,b),Im(a,c)))),F(a),F(b),F(c))
rule('hilbert-DNE',D(Im(neg(neg(a)),a)),F(a))
rule('forall-elim',D(Im(All(a),b)),F(a),T(t),Af(Pl(t),a,b))
rule('forall-dist',D(Im(All(Im(c,b)),Im(a,All(b)))),F(a),F(b),Af(Sh(),a,c))
rule('eq-refl',D(Eq(t,t)),T(t))
rule('eq-subst',D(Im(Eq(t,u),Im(b,c))),T(t),T(u),F(a),Af(Pl(t),a,b),Af(Pl(u),a,c))
rule('succ-nonzero',D(neg(Eq(succ(t),zero))),T(t))
rule('succ-inj',D(Im(Eq(succ(t),succ(u)),Eq(t,u))),T(t),T(u))
rule('def-zero',D(Eq(A(FZ(k),r),zero)),Ts(r,k))
rule('def-proj',D(Eq(A(Pr(k,i),r),t)),Ts(r,k),Lt(i,k),Nth(r,i,t))
rule('def-comp',D(Eq(A(Co(k,g,p),r),A(g,q))),Fun(g,m),FL(p,k,m),Ts(r,k),Apps(p,r,q))
rule('def-rec-zero',D(Eq(A(Re(g,h),P(zero,r)),A(g,r))),Fun(g,k),Fun(h,N(N(k))),Ts(r,k))
rule('def-rec-succ',D(Eq(A(Re(g,h),P(succ(t),r)),A(h,P(t,P(A(Re(g,h),P(t,r)),r))))),
     Fun(g,k),Fun(h,N(N(k))),T(t),Ts(r,k))
rule('qf-induction',D(Im(b,Im(All(Im(a,c)),All(a)))),Q(a),Af(Pl(zero),a,b),Af(Ke(succ(V(O))),a,c))
rule('modus-ponens',D(b),D(a),D(Im(a,b)))
rule('generalize',D(All(a)),D(a))

def variables(*trees):
    out=[]
    def walk(x):
        if isinstance(x,str):
            if x not in out: out.append(x)
        elif isinstance(x,Pair): walk(x.l); walk(x.r)
    for tree in trees: walk(tree)
    return out

def length(x):
    if isinstance(x,Pair): return 1+length(x.l)+length(x.r)
    return 1
