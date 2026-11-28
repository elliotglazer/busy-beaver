"""Shared-line unrestricted ordinary T2 checker with an explicit FH upper-bound goal."""
from pathlib import Path
import hashlib, importlib.util, json, sys
HERE=Path(__file__).resolve().parent
R=HERE.parent/'efa-large-20261127'/'efa1887'/'reviewed1922'/'ordinary-proof'/'rules.py'
spec=importlib.util.spec_from_file_location('ordinary_donor_rules',R);m=importlib.util.module_from_spec(spec)
sys.modules[spec.name]=m;spec.loader.exec_module(m)
# Existing tags are retained. In this bank Pow denotes smash and Lt denotes <=.
m.names.extend(['Length','Half','Seen','Just','Rows','Output','Numeral'])
Z,S,A,M,Sm,V,Bot,E,Le,I,All=m.Z,m.S,m.Add,m.Mul,m.Pow,m.V,m.Bot,m.Eq,m.Lt,m.Im,m.All
Len,Hf,Seen,Just,Rows,Out,Num=map(m.constructor,['Length','Half','Seen','Just','Rows','Output','Numeral'])
zero=Z();one=S(zero);two=S(one);N=m.N;P=m.P
Not,And,Iff=m.neg,m.conj,m.iff
def Or(x,y):return I(Not(x),y)
def neq(x,y):return Not(E(x,y))
def lt(x,y):return And(Le(x,y),neq(x,y))
def allinst(form,k):
    for _ in range(k):form=All(form)
    return form
def v(i):
    x=m.O
    for _ in range(i):x=N(x)
    return V(x)
def binconst(n):
    out=zero
    for b in bin(n)[2:]:
        out=M(two,out)
        if b=='1':out=S(out)
    return out

orig=m.rules.copy()
drop={'pow-zero','pow-succ','order-definition','modus-ponens','generalize'}
m.rules[:]=[r for r in orig if r[0] not in drop]
for name,C in [('len',Len),('half',Hf)]:
    m.rule('term-'+name,m.T(C('t')),m.T('t'))
    m.rule('shift-'+name,m.St(C('t'),C('u')),m.St('t','u'))
    m.rule('action-'+name,m.At('e',C('t'),C('u')),m.At('e','t','u'))
# Closed universal BASIC rows, in Buss Chapter II sec.1.3.3.1, printed p.101.
# a,b,c,d are outer-to-inner parameters, while the trees use de Bruijn indices.
def basic(label,k,fn):
    vs=[v(i) for i in reversed(range(k))]
    m.rule('basic-'+label,m.D(allinst(fn(*vs),k)))
dbl=lambda x:M(two,x)
basic('successor-monotone',2,lambda a,b:I(Le(a,b),Le(a,S(b))))
basic('nonfix',1,lambda a:neq(a,S(a)))
basic('least',1,lambda a:Le(zero,a))
basic('strict-successor',2,lambda a,b:Iff(lt(a,b),Le(S(a),b)))
basic('double-nonzero',1,lambda a:I(neq(a,zero),neq(dbl(a),zero)))
basic('total-order',2,lambda a,b:Or(Le(a,b),Le(b,a)))
basic('antisym',2,lambda a,b:I(And(Le(a,b),Le(b,a)),E(a,b)))
basic('trans',3,lambda a,b,c:I(And(Le(a,b),Le(b,c)),Le(a,c)))
basic('len-zero',0,lambda:E(Len(zero),zero))
basic('len-one',0,lambda:E(Len(one),one))
basic('len-double',1,lambda a:I(neq(a,zero),And(E(Len(dbl(a)),S(Len(a))),E(Len(S(dbl(a))),S(Len(a))))))
basic('len-order',2,lambda a,b:I(Le(a,b),Le(Len(a),Len(b))))
basic('len-smash',2,lambda a,b:E(Len(Sm(a,b)),S(M(Len(a),Len(b)))))
basic('smash-zero',1,lambda a:E(Sm(zero,a),one))
basic('smash-one-double',1,lambda a:I(neq(a,zero),And(E(Sm(one,dbl(a)),dbl(Sm(one,a))),E(Sm(one,S(dbl(a))),dbl(Sm(one,a))))))
basic('smash-comm',2,lambda a,b:E(Sm(a,b),Sm(b,a)))
basic('smash-length-ext',3,lambda a,b,c:I(E(Len(a),Len(b)),E(Sm(a,c),Sm(b,c))))
basic('smash-product',4,lambda a,b,c,d:I(E(Len(a),A(Len(b),Len(c))),E(Sm(a,d),M(Sm(b,d),Sm(c,d)))))
basic('sum-lower',2,lambda a,b:Le(a,A(a,b)))
basic('double-gap',2,lambda a,b:I(lt(a,b),lt(S(dbl(a)),dbl(b))))
basic('sum-comm',2,lambda a,b:E(A(a,b),A(b,a)))
basic('sum-zero',1,lambda a:E(A(a,zero),a))
basic('sum-successor',2,lambda a,b:E(A(a,S(b)),S(A(a,b))))
basic('sum-assoc',3,lambda a,b,c:E(A(A(a,b),c),A(a,A(b,c))))
basic('sum-cancel',3,lambda a,b,c:Iff(Le(A(a,b),A(a,c)),Le(b,c)))
basic('product-zero',1,lambda a:E(M(a,zero),zero))
basic('product-successor',2,lambda a,b:E(M(a,S(b)),A(M(a,b),a)))
basic('product-comm',2,lambda a,b:E(M(a,b),M(b,a)))
basic('distribution',3,lambda a,b,c:E(M(a,A(b,c)),A(M(a,b),M(a,c))))
basic('product-cancel',3,lambda a,b,c:I(Le(one,a),Iff(Le(M(a,b),M(a,c)),Le(b,c))))
basic('length-half',1,lambda a:I(neq(a,zero),E(Len(a),S(Len(Hf(a))))))
basic('half-characterization',2,lambda a,b:Iff(E(a,Hf(b)),Or(E(dbl(a),b),E(S(dbl(a)),b))))
# D contains logical/theory axioms only. Explicit row lists permit earlier
# lines to be used often without copying their proof subtrees.
m.rule('member-head',Seen('a',P('a','xs')))
m.rule('member-tail',Seen('a',P('b','xs')),Seen('a','xs'))
m.rule('just-axiom',Just('a','xs'),m.D('a'))
m.rule('just-mp',Just('b','xs'),Seen('a','xs'),Seen(I('a','b'),'xs'))
m.rule('just-gen',Just(All('a'),'xs'),Seen('a','xs'))
m.rule('rows-empty',Rows(0))
m.rule('rows-cons',Rows(P('a','xs')),Rows('xs'),Just('a','xs'))
m.rule('numeral-zero',Num(zero))
m.rule('numeral-succ',Num(S('n')),Num('n'))
