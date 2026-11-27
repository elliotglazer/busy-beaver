"""Arity-checked primitive-recursive function and free-variable term compiler.
Recursion index is the first argument; the step takes(index,previous,parameters).
This module compiles definitions and substitution, not classical first-order proofs.
"""
from pathlib import Path
from functools import cache
import json
from pra12_calibration import Proof

Zero=lambda n:('zero',n)
Succ=('succ',)
Proj=lambda n,i:('proj',n,i)
Comp=lambda n,g,*fs:('comp',n,g,tuple(fs))
Rec=lambda g,h:('rec',g,h)
Var=lambda i:('var',i)
App=lambda f,*xs:('app',f,tuple(xs))

@cache
def arity(f):
    assert isinstance(f,tuple) and f
    if f[0]=='zero':assert len(f)==2 and type(f[1])is int and f[1]>=0;return f[1]
    if f[0]=='succ':assert len(f)==1;return 1
    if f[0]=='proj':
        assert len(f)==3 and type(f[1])is int and type(f[2])is int and f[1]>0 and 0<=f[2]<f[1]
        return f[1]
    if f[0]=='comp':
        assert len(f)==4 and type(f[1])is int and f[1]>=0
        m=arity(f[2]);assert m>=1 and len(f[3])==m
        assert all(arity(g)==f[1]for g in f[3]);return f[1]
    assert f[0]=='rec'and len(f)==3
    n=arity(f[1]);assert arity(f[2])==n+2;return n+1

def substitute(t,sigma):
    if t[0]=='var':assert 0<=t[1]<len(sigma);return sigma[t[1]]
    assert t[0]=='app';return App(t[1],*(substitute(x,sigma)for x in t[2]))

class Compiler(Proof):
    def __init__(self):super().__init__();self.functions={};self.recurrence_cache={}
    def tuple(self,values):
        if not values:return self.Z
        if len(values)==1:return values[0]
        return self.P(values[0],self.tuple(values[1:]))
    def projection(self,n,i):
        assert n>=1 and 0<=i<n
        if n==1:return self.I
        if i==0:return self.L
        if n==2:return self.R
        return self.C(self.projection(n-1,i-1),self.R)
    def rawrec(self,g,h):
        init=self.P(self.Z,self.P(g,self.I))
        advance=self.P(self.C(self.S,self.L),self.P(h,self.C(self.R,self.R)))
        return self.C(self.C(self.L,self.R),self.It(init,advance))
    def function(self,f):
        n=arity(f)
        if f in self.functions:return self.functions[f]
        tag=f[0]
        if tag=='zero':out=self.Z
        elif tag=='succ':out=self.S
        elif tag=='proj':out=self.projection(n,f[2])
        elif tag=='comp':
            out=self.C(self.function(f[2]),self.tuple([self.function(g)for g in f[3]]))
            # Every nullary representation is structurally constant.
            if n==0:out=self.C(out,self.Z)
        else:
            g,h=self.function(f[1]),self.function(f[2])
            if n==1:
                h=self.C(h,self.P(self.L,self.C(self.L,self.R)))
                out=self.C(self.rawrec(g,h),self.P(self.I,self.Z))
            else:out=self.rawrec(g,h)
        self.functions[f]=out;return out
    def term(self,t,context):
        assert context>=1
        if t[0]=='var':return self.projection(context,t[1])
        assert t[0]=='app';f,xs=t[1:];n=arity(f);assert len(xs)==n
        args=[self.term(x,context)for x in xs]
        return self.function(f)if n==0 else self.C(self.function(f),self.tuple(args))
    def left_id(self,f):
        return self.trans(self.distro(self.L,self.R,f),self.eta(f))
    def tuple_cong(self,ps):
        if not ps:return self.refl(self.Z)
        if len(ps)==1:return ps[0]
        return self.pair_cong(ps[0],self.tuple_cong(ps[1:]))
    def tuple_composition(self,values,arg):
        if not values:return self.ax(2,arg)
        if len(values)==1:return self.refl(self.C(values[0],arg))
        first=self.distro(values[0],self.tuple(values[1:]),arg)
        return self.trans(first,self.pair_cong(self.refl(self.C(values[0],arg)),self.tuple_composition(values[1:],arg)))
    def projection_rule(self,values,i):
        n=len(values);assert n>=1 and 0<=i<n
        if n==1:return self.left_id(values[0])
        tail=self.tuple(values[1:])
        if i==0:return self.ax(3,values[0],tail)
        if n==2:return self.ax(4,values[0],tail)
        q=self.projection(n-1,i-1);packed=self.tuple(values)
        return self.trans(self.ax(0,q,self.R,packed),self.trans(self.right(q,self.ax(4,values[0],tail)),self.projection_rule(values[1:],i-1)))
    def tuple_eta(self,n):
        assert n>=1
        if n<=2:return self.refl(self.I)
        ps=[self.projection(n-1,i)for i in range(n-1)]
        inner=self.sym(self.tuple_composition(ps,self.R))
        inner=self.trans(inner,self.left(self.tuple_eta(n-1),self.R))
        inner=self.trans(inner,self.left_id(self.R))
        return self.pair_cong(self.refl(self.L),inner)
    def constant_rule(self,f,arg):
        assert arity(f)==0
        F=self.function(f)
        if f[0]=='zero':return self.ax(2,arg)
        assert f[0]=='comp'and self.a.nodes[F][0]=='C'and self.a.nodes[F][2]==self.Z
        raw=self.a.nodes[F][1]
        return self.trans(self.ax(0,raw,self.Z,arg),self.right(raw,self.ax(2,arg)))
    def composition_equation(self,f):
        assert f[0]=='comp';n=arity(f);G=self.function(f[2]);fs=[self.function(g)for g in f[3]]
        raw=self.C(G,self.tuple(fs));F=self.function(f)
        if n:return self.refl(F)
        proof=self.trans(self.ax(0,G,self.tuple(fs),self.Z),self.right(G,self.tuple_composition(fs,self.Z)))
        proof=self.trans(proof,self.right(G,self.tuple_cong([self.constant_rule(g,self.Z)for g in f[3]])))
        assert self.eq(proof)==(F,raw);return proof
    def substitution_rule(self,t,source_context,sigma,target_context):
        assert len(sigma)==source_context and source_context>=1 and target_context>=1
        args=[self.term(x,target_context)for x in sigma];valuation=self.tuple(args)
        old=self.term(t,source_context);new=self.term(substitute(t,sigma),target_context)
        if t[0]=='var':return self.sym(self.projection_rule(args,t[1]))
        f,xs=t[1:]
        if not xs:return self.sym(self.constant_rule(f,valuation))
        child=[self.substitution_rule(x,source_context,sigma,target_context)for x in xs]
        F=self.function(f);oldargs=[self.term(x,source_context)for x in xs]
        result=self.right(F,self.tuple_cong(child))
        result=self.trans(result,self.right(F,self.sym(self.tuple_composition(oldargs,valuation))))
        result=self.trans(result,self.sym(self.ax(0,F,self.tuple(oldargs),valuation)))
        assert self.eq(result)==(new,self.C(old,valuation));return result
    def import_recursion(self,g,h):
        cert=json.loads(Path(__file__).with_name('pra12-recursion-calibration.json').read_text())
        assert cert['premises']==[];nodes={};lines={}
        for i,(op,*xs)in enumerate(cert['nodes']):
            if op=='parameter':out={'g':g,'h':h}[xs[0]]
            elif op in('Z','S','L','R'):out=getattr(self,op)
            else:out=self.a.put(op,*(nodes[x]for x in xs))
            nodes[i]=out
        for i,row in enumerate(cert['proof']):
            assert row[0]in('AX','MP')
            lines[i]=self.ax(row[1],*(nodes[x]for x in row[2:]))if row[0]=='AX'else self.mp(lines[row[1]],lines[row[2]])
        return {name:lines[end['line']]for name,end in cert['conclusions'].items()}
    def recurrence(self,f):
        assert f[0]=='rec';n=arity(f[1]);F=self.function(f)
        if f in self.recurrence_cache:return self.recurrence_cache[f]
        G,H=self.function(f[1]),self.function(f[2]);W=H if n else self.C(H,self.P(self.L,self.C(self.L,self.R)))
        facts=self.import_recursion(G,W)
        if n:
            base=facts['ordinary_recursion_base'];step=facts['ordinary_recursion_step']
            assert self.eq(base)==(self.C(F,self.B),G)
            assert self.eq(step)==(self.C(F,self.T),self.C(H,self.D(F)))
        else:
            embed=self.P(self.I,self.Z)
            base=self.transport(self.left(facts['ordinary_recursion_base'],self.Z),self.C(F,self.Z),G)
            step=self.transport(self.left(facts['ordinary_recursion_step'],embed),self.C(F,self.S),self.C(H,self.P(self.I,F)))
        self.recurrence_cache[f]=(base,step);return base,step

def main():
    p=Compiler();count=Rec(Zero(0),Comp(2,Succ,Proj(2,1)))
    one=Comp(0,Succ,Zero(0));add=Rec(Proj(1,0),Comp(3,Succ,Proj(3,1)))
    cb,cs=p.recurrence(count);ab,ast=p.recurrence(add)
    # Generic three-variable projection and eta use schematic term parameters.
    args=[p.V(x)for x in('u','v','w')]
    pr=[p.projection_rule(args,i)for i in range(3)];eta=p.tuple_eta(3)
    term=App(count,Var(0));sigma=[App(one),Var(1)]
    subst=p.substitution_rule(term,2,sigma,2)
    facts={'nullary_composition_definition':p.composition_equation(one),'nullary_parameter_recursion_base':cb,'nullary_parameter_recursion_step':cs,'addition_base':ab,'addition_step':ast,'projection0':pr[0],'projection1':pr[1],'projection2':pr[2],'tuple3_eta':eta,'substitution_example':subst}
    defs={'count':p.function(count),'one':p.function(one),'add':p.function(add),'count_source':count,'one_source':one,'add_source':add,'term_source':term,'sigma_source':sigma,'compiled_term':p.term(term,2),'compiled_substitution':p.tuple([p.term(t,2)for t in sigma]),'compiled_substituted_term':p.term(substitute(term,sigma),2)}
    result=p.save(Path(__file__).with_name('pra12-compiler-example.json'),facts,defs)
    # Ill-arity descriptors and out-of-range variables must fail immediately.
    negatives=0
    for bad in[Proj(0,0),Proj(2,2),Comp(1,Succ,Zero(2)),Rec(Zero(1),Succ)]:
        try:arity(bad)
        except AssertionError:negatives+=1
        else:raise AssertionError('bad arity accepted')
    result['negative_arity_controls']=negatives
    Path(__file__).with_name('pra12-compiler-example-report.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result,indent=2))
if __name__=='__main__':main()


