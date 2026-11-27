"""Construct actual auxiliary equational certificates for Boolean masks at arbitrary arity.

No term whose function head is the supplied opaque F is evaluated. The only checker
used is the frozen nine-tag verifier. A prefixed unused parameter covers arity zero.
"""
from pathlib import Path
import sys,json
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'pra243'))
import equation_checker as eq
V=eq.variable; app=eq.app
Z=lambda k:('zero',k)
S=('succ',);proj=lambda k,i:('proj',k,i)
comp=lambda k,g,*fs:('comp',k,g,tuple(fs))
rec=lambda g,h:('rec',g,h)
z=app(Z(0));succ=lambda t:app(S,t);one=succ(z)
onefn=comp(0,S,Z(0))
N=rec(onefn,Z(2))
addstep=comp(3,S,proj(3,1));ADD=rec(proj(1,0),addstep)
mulstep=comp(3,ADD,proj(3,1),proj(3,2));MUL=rec(Z(1),mulstep)
def insert(t,terms):return eq.subst(t,tuple(terms))
def lift(t,k):return insert(t,[V(i+1) for i in range(k)])
class Proof:
    def __init__(self):self.rows=[];self.known=[]
    def put(self,row,k,x,y):
        self.rows.append(row);self.known.append((k,x,y));return len(self.rows)-1
    def refl(self,k,t):return self.put(('REFL',k,t),k,t,t)
    def sym(self,i):
        k,x,y=self.known[i];return self.put(('SYM',i),k,y,x)
    def trans(self,i,j):
        k,x,y=self.known[i];l,u,v=self.known[j];assert k==l and y==u
        return self.put(('TRANS',i,j),k,x,v)
    def cong(self,k,f,ids):
        ps=[self.known[j] for j in ids];assert len(ids)==eq.arity(f) and all(l==k for l,x,y in ps)
        return self.put(('CONG',k,f,tuple(ids)),k,app(f,*(x for l,x,y in ps)),app(f,*(y for l,x,y in ps)))
    def subst(self,i,k,terms):
        _,a,b=self.known[i]
        return self.put(('SUBST',i,k,tuple(terms)),k,insert(a,terms),insert(b,terms))
    def defin(self,k,t):
        f,args=t[1:];tag=f[0]
        if tag=='zero':r=z
        elif tag=='proj':r=args[f[2]]
        else:
            assert tag=='comp'
            r=app(f[2],*(app(g,*args)for g in f[3]))
        return self.put(('DEF',k,f,args),k,t,r)
    def recurse(self,k,t):
        f,(n,*vs)=t[1:];vs=tuple(vs)
        if n==z:return self.put(('REC0',k,f,vs),k,t,app(f[1],*vs))
        assert n[0]=='app' and n[1]==S
        u=n[2][0]
        return self.put(('RECS',k,f,u,vs),k,t,app(f[2],u,app(f,u,*vs),*vs))
    def reduce(self,k,t,opaque):
        """Normalize the small background language only; opaque term heads are never unfolded."""
        if t[0]=='var':return self.refl(k,t)
        f,args=t[1:]
        first=self.cong(k,f,[self.reduce(k,a,opaque)for a in args])
        _,_,v=self.known[first];f,args=v[1:]
        if f==opaque or v==z:return first
        if f in (onefn,addstep,mulstep) or f[0] in ('proj','zero'):step=self.defin(k,v)
        elif f in (N,ADD,MUL) and (args[0]==z or args[0][0]=='app'and args[0][1]==S):step=self.recurse(k,v)
        else:return first
        last=self.reduce(k,self.known[step][2],opaque)
        return self.trans(first,self.trans(step,last))
    def equal(self,k,l,r,opaque):
        a=self.reduce(k,l,opaque);b=self.reduce(k,r,opaque)
        assert self.known[a][2]==self.known[b][2]
        return self.trans(a,self.sym(b))
    def cases(self,k,l,r,opaque):
        """Goodstein with step W(n,old,a)=l(Sn,a), independent of old."""
        assert k>=2
        base=[z]+[V(i)for i in range(k-1)]
        st=[succ(V(0))]+[V(i)for i in range(1,k)]
        ls=insert(l,st);rs=insert(r,st)
        a=self.equal(k-1,insert(l,base),insert(r,base),opaque)
        w=insert(ls,[V(0)]+[V(i+1)for i in range(1,k)])
        b=self.refl(k,ls);c=self.equal(k,ls,rs,opaque)
        return self.put(('GOODSTEIN',k,l,r,w,a,b,c),k,l,r)
def mask(b,x):return app(MUL,b,x)
def certificate(arity):
    # A fresh opaque function constructor of every desired arity. Its definition never appears.
    op=comp(arity,S,Z(arity))
    k=max(2,arity+1);p=Proof();b=app(N,V(0))
    args=[V(i+1)for i in range(arity)]
    l=mask(b,app(op,*args));r=mask(b,app(op,*(mask(b,x)for x in args)))
    # For arity zero we deliberately retain a dummy and discharge it.
    # onefn=Comp(0,S,Z(0)) is used to define N, so choose syntactically distinct F.
    if arity==0:
        op=comp(0,S,op)
        l=mask(b,app(op));r=mask(b,app(op))
    end=p.cases(k,l,r,op)
    if arity==0:end=p.subst(end,1,[V(0),z])
    outputs=eq.check(p.rows)
    assert outputs==p.known and outputs[end]==(arity+1,l,r)
    assert not any(row[0] in ('DEF','REC0','RECS') and row[2]==op for row in p.rows)
    return len(p.rows),len([r for r in p.rows if r[0]=='GOODSTEIN'])
def dummy_test():
    p=Proof();v=V(0);n=app(N,v);r=app(N,app(N,n))
    end=p.cases(2,n,r,('non-language-marker',))
    last=p.subst(end,1,[v,z]);out=eq.check(p.rows)
    assert out[last]==(1,n,r)
    bad=p.rows.copy();row=list(bad[end]);row[1]=1;bad[end]=tuple(row)
    try:eq.check(bad)
    except AssertionError:pass
    else:raise AssertionError('illegal parameter-free Goodstein accepted')
    return len(out)
if __name__=='__main__':
    tests={str(k):certificate(k) for k in range(9)}
    print(json.dumps({'mask_arity_0_to_8_rows_and_Goodstein':tests,'dummy_unary_normalization_rows':dummy_test(),
                      'unfoldings_of_opaque_symbols':0,'illegal_arity_one_Goodstein':'rejected'},indent=2))
