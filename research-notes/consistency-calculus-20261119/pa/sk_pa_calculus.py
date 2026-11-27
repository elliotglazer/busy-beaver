"""Complete binder-free PA proof format, not a literal Turing-machine compiler.

Ground simply-typed SK terms of type o are propositions. Quantification is
only over natural numbers. A typed one-step SK conversion is an explicit
proof command, so no normalization oracle occurs in the checker.
"""
from collections import Counter
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
def app(f, *xs):
    for x in xs: f = ('@', f, x)
    return f
def imp(p, q): return app('imp', p, q)
def neg(p): return imp(p, 'false')
def eq(x, y): return app('eq', x, y)
def suc(x): return app('succ', x)
def add(x, y): return app('add', x, y)
def mul(x, y): return app('mul', x, y)
def all_(p): return app('all', p)
def mu(p): return app('mu', p)
def occurs(x, t):
    return t == x if isinstance(t, str) else occurs(x, t[1]) or occurs(x, t[2])
def abstract(x, t):
    if t == x: return app('S', 'K', 'K')
    if not occurs(x, t): return app('K', t)
    assert not isinstance(t, str)
    return app('S', abstract(x, t[1]), abstract(x, t[2]))

a,b,c = 'a','b','c'
step = abstract('x', imp(app(a, 'x'), app(a, suc('x'))))
BASIS = {
    'L1': imp(a, imp(b, a)),
    'L2': imp(imp(a, imp(b,c)), imp(imp(a,b), imp(a,c))),
    'L3': imp(imp(neg(a),neg(b)), imp(b,a)),
    'eq_refl': eq(a,a),
    'eq_subst': imp(eq(a,b),imp(app(c,a),app(c,b))),
    'all_elim': imp(all_(a),app(a,b)),
    'all_intro_witness': imp(app(a,mu(a)),all_(a)),
    'succ_nonzero': neg(eq(suc(a),'zero')),
    'succ_injective': imp(eq(suc(a),suc(b)),eq(a,b)),
    'add_zero': eq(add(a,'zero'),a),
    'add_succ': eq(add(a,suc(b)),suc(add(a,b))),
    'mul_zero': eq(mul(a,'zero'),'zero'),
    'mul_succ': eq(mul(a,suc(b)),add(mul(a,b),a)),
    'induction': imp(app(a,'zero'),imp(all_(step),all_(a))),
}

def instantiate(t, env):
    if isinstance(t, str): return env.get(t,t)
    return ('@',instantiate(t[1],env),instantiate(t[2],env))
def arrow(a,b): return ('->',a,b)

class TypeCheck:
    def __init__(self): self.next=0;self.sub={};self.metas={}
    def fresh(self): self.next+=1;return self.next
    def resolve(self,t):
        while isinstance(t,int) and t in self.sub:t=self.sub[t]
        return t
    def occurs(self,v,t):
        t=self.resolve(t)
        return t==v if not isinstance(t,tuple) else self.occurs(v,t[1]) or self.occurs(v,t[2])
    def unify(self,a,b):
        a,b=self.resolve(a),self.resolve(b)
        if a==b:return
        if isinstance(a,int):
            if self.occurs(a,b):raise ValueError('infinite type')
            self.sub[a]=b;return
        if isinstance(b,int):return self.unify(b,a)
        if isinstance(a,tuple) and isinstance(b,tuple):
            self.unify(a[1],b[1]);self.unify(a[2],b[2]);return
        raise ValueError(('type mismatch',a,b))
    def infer(self,t,allow_metas=False):
        n,o='n','o'
        sig={'zero':n,'succ':arrow(n,n),'add':arrow(n,arrow(n,n)),
             'mul':arrow(n,arrow(n,n)),'eq':arrow(n,arrow(n,o)),
             'false':o,'imp':arrow(o,arrow(o,o)),
             'all':arrow(arrow(n,o),o),'mu':arrow(arrow(n,o),n)}
        if isinstance(t,str):
            if t in sig:return sig[t]
            if t=='K':
                a,b=self.fresh(),self.fresh();return arrow(a,arrow(b,a))
            if t=='S':
                a,b,c=self.fresh(),self.fresh(),self.fresh()
                return arrow(arrow(a,arrow(b,c)),arrow(arrow(a,b),arrow(a,c)))
            if allow_metas:
                if t not in self.metas:self.metas[t]=self.fresh()
                return self.metas[t]
            raise ValueError(('unknown symbol',t))
        if not isinstance(t,tuple) or len(t)!=3 or t[0]!='@':raise ValueError('bad term')
        f,x=self.infer(t[1],allow_metas),self.infer(t[2],allow_metas)
        out=self.fresh();self.unify(f,arrow(x,out));return out
    def formula(self,t,allow_metas=False):self.unify(self.infer(t,allow_metas),'o');return True

def unapps(t):
    xs=[]
    while not isinstance(t,str):xs.append(t[2]);t=t[1]
    return t,list(reversed(xs))
def sk_root(t):
    h,xs=unapps(t)
    if h=='K' and len(xs)>=2:return app(xs[0],*xs[2:])
    if h=='S' and len(xs)>=3:return app(app(xs[0],xs[2]),app(xs[1],xs[2]),*xs[3:])
    raise ValueError('not an SK redex')
def one_step(t,path):
    if not path:return sk_root(t)
    if isinstance(t,str) or path[0] not in(0,1):raise ValueError('bad reduction path')
    side=path[0]+1;parts=list(t);parts[side]=one_step(t[side],path[1:]);return tuple(parts)
def check(proof):
    """A finite local checker. A valid proof ends with its final ground formula."""
    done=[]
    for command in proof:
        kind=command[0]
        if kind=='axiom':
            _,name,env=command;t=instantiate(BASIS[name],env)
        elif kind=='mp':
            _,i,j=command
            if not 0<=i<len(done) or not 0<=j<len(done):raise ValueError('forward reference')
            p=done[i];h,args=unapps(done[j])
            if h!='imp' or len(args)!=2 or args[0]!=p:raise ValueError('bad MP')
            t=args[1]
        elif kind=='convert':
            _,i,t,path,reverse=command
            if not 0<=i<len(done):raise ValueError('forward reference')
            before,after=(t,done[i]) if reverse else (done[i],t)
            if one_step(before,path)!=after:raise ValueError('bad conversion')
        else:raise ValueError('bad command')
        TypeCheck().formula(t)
        done.append(t)
    if not done:raise ValueError('empty proof')
    return done[-1]

def main():
    for t in BASIS.values():TypeCheck().formula(t,True)
    p='false';ident=imp(p,p)
    proof=[('axiom','L1',{'a':p,'b':imp(p,p)}),
           ('axiom','L1',{'a':p,'b':p}),
           ('axiom','L2',{'a':p,'b':imp(p,p),'c':p}),
           ('mp',0,2),('mp',1,3)]
    assert check(proof)==ident
    pred=app('K',ident)
    proof += [('convert',4,app(pred,mu(pred)),[],True),
              ('axiom','all_intro_witness',{'a':pred}),('mp',5,6)]
    assert check(proof)==all_(pred)
    bad=[('axiom','all_intro_witness',{'a':'zero'})]
    try:check(bad);raise AssertionError('malformed instance accepted')
    except ValueError:pass
    try:TypeCheck().formula(app('S','S'));raise AssertionError('nonformula accepted')
    except ValueError:pass
    raw={'status':'COMPLETE_ALGORITHMIC_CALCULUS_NOT_LITERAL_TM','basis':BASIS,
         'axiom_families':len(BASIS),'proof_commands':['axiom with typed ground instance','modus ponens','one contextual typed SK reduction or expansion'],
         'typing_is_mandatory':True,'quantification_domain':'natural numbers only',
         'sample_proof':proof,'sample_proof_checked':True,
         'negative_checks':['ill-typed all-intro instance rejected','nonpropositional term rejected']}
    (HERE/'sk-pa-calculus.json').write_text(json.dumps(raw,indent=2)+'\n')
    print(json.dumps({k:v for k,v in raw.items() if k not in('basis','sample_proof')}))
if __name__=='__main__':main()
