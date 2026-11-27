"""A small, assumption-free equation calculus for free-variable PRA.
This syntax checker is independent of the algebra proof generator.
The compiler of all rules, including Goodstein, is separate from this checker.
"""
from functools import cache

@cache
def arity(f):
    assert isinstance(f,tuple) and f
    tag=f[0]
    if tag=='zero':
        assert len(f)==2 and type(f[1])is int and f[1]>=0
        return f[1]
    if tag=='succ':assert len(f)==1;return 1
    if tag=='proj':
        assert len(f)==3 and type(f[1])is int and type(f[2])is int and 1<=f[1] and 0<=f[2]<f[1]
        return f[1]
    if tag=='comp':
        assert len(f)==4 and type(f[1])is int and f[1]>=0 and isinstance(f[3],tuple)
        n=arity(f[2]);assert n>=1 and len(f[3])==n and all(arity(g)==f[1]for g in f[3])
        return f[1]
    assert tag=='rec' and len(f)==3
    n=arity(f[1]);assert arity(f[2])==n+2;return n+1

def variable(i):return('var',i)
def app(f,*xs):return('app',f,tuple(xs))
def zero():return app(('zero',0))
def successor(t):return app(('succ',),t)

def term(t,k):
    assert type(k)is int and k>=1 and isinstance(t,tuple)
    if t[0]=='var':
        assert len(t)==2 and type(t[1])is int and 0<=t[1]<k
    else:
        assert len(t)==3 and t[0]=='app' and isinstance(t[2],tuple)
        assert arity(t[1])==len(t[2])
        for x in t[2]:term(x,k)
    return t

def subst(t,sigma):
    if t[0]=='var':return sigma[t[1]]
    return app(t[1],*(subst(x,sigma)for x in t[2]))

def equation(k,a,b):term(a,k);term(b,k);return(k,a,b)

def goodstein_premises(k,f,g,w):
    assert type(k)is int and k>=2
    term(f,k);term(g,k);term(w,k+1)
    base=(zero(),*(variable(i)for i in range(k-1)))
    step=(successor(variable(0)),*(variable(i)for i in range(1,k)))
    wf=(variable(0),f,*(variable(i)for i in range(1,k)))
    wg=(variable(0),g,*(variable(i)for i in range(1,k)))
    return(equation(k-1,subst(f,base),subst(g,base)),
           equation(k,subst(f,step),subst(w,wf)),
           equation(k,subst(w,wg),subst(g,step)))

def check(rows):
    values=[]
    def previous(i):
        assert type(i)is int and 0<=i<len(values),'only earlier proof lines may be cited'
        return values[i]
    for row in rows:
        assert isinstance(row,tuple) and row;tag=row[0]
        if tag=='REFL':
            assert len(row)==3;_,k,t=row;out=equation(k,t,t)
        elif tag=='SYM':
            assert len(row)==2;k,a,b=previous(row[1]);out=(k,b,a)
        elif tag=='TRANS':
            assert len(row)==3;k,a,b=previous(row[1]);l,c,d=previous(row[2]);assert k==l and b==c;out=(k,a,d)
        elif tag=='CONG':
            assert len(row)==4;_,k,f,refs=row;assert isinstance(refs,tuple) and len(refs)==arity(f)
            eqs=[previous(i)for i in refs];assert all(e[0]==k for e in eqs)
            out=equation(k,app(f,*(e[1]for e in eqs)),app(f,*(e[2]for e in eqs)))
        elif tag=='SUBST':
            assert len(row)==4;_,i,l,sigma=row;k,a,b=previous(i)
            assert isinstance(sigma,tuple) and len(sigma)==k
            for t in sigma:term(t,l)
            out=equation(l,subst(a,sigma),subst(b,sigma))
        elif tag=='DEF':
            assert len(row)==4;_,k,f,args=row;assert isinstance(args,tuple) and len(args)==arity(f)
            for t in args:term(t,k)
            a=app(f,*args)
            if f[0]=='zero':b=zero()
            elif f[0]=='proj':b=args[f[2]]
            else:
                assert f[0]=='comp','successor and recursion have no DEF rule'
                b=app(f[2],*(app(g,*args)for g in f[3]))
            out=equation(k,a,b)
        elif tag in('REC0','RECS'):
            assert len(row)==(4 if tag=='REC0'else 5)
            _,k,f,*rest=row;assert f[0]=='rec';n=arity(f)-1
            args=rest[-1];assert isinstance(args,tuple) and len(args)==n
            for t in args:term(t,k)
            if tag=='REC0':a=app(f,zero(),*args);b=app(f[1],*args)
            else:
                t=rest[0];term(t,k);a=app(f,successor(t),*args);b=app(f[2],t,app(f,t,*args),*args)
            out=equation(k,a,b)
        else:
            assert tag=='GOODSTEIN' and len(row)==8
            _,k,f,g,w,i,j,l=row
            assert tuple(previous(q)for q in(i,j,l))==goodstein_premises(k,f,g,w)
            out=equation(k,f,g)
        values.append(out)
    return values
