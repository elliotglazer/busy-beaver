"""Literal max-identity source proof via a PR common accumulator.
All arithmetic rewrites cite earlier source proofs; there is no quotient,
conditional arithmetic axiom, cancellation oracle or numerical evaluation.
"""
from pathlib import Path
import json,sys
from pra12_boolean import SourceProof,NZ,PRED,ADD,SUB,Z,O
from pra12_compiler import Zero,Succ,Proj,Comp,Rec,Var,App,arity,substitute
from pra12_equation_compiler import EquationCompiler
import pra12_equations as source
SGN=Comp(1,NZ,NZ)
A=lambda x,y:App(ADD,x,y)
D=lambda x,y:App(SUB,y,x) # x minus y, truncated.
S=lambda x:App(Succ,x)
P=lambda x:App(PRED,x)
Q=lambda x:App(SGN,x)

def lift_constant(f,k):
    assert arity(f)==0
    if f[0]=='zero':return Zero(k)
    assert f[0]=='comp';return Comp(k,f[2],*(lift_constant(g,k)for g in f[3]))
def abstract(t,k):
    if t[0]=='var':return Proj(k,t[1])
    f,args=t[1:]
    return Comp(k,f,*(abstract(x,k)for x in args))if args else lift_constant(f,k)

class Arithmetic(SourceProof):
    def __init__(self):super().__init__(2);self.rules=[];self.simp_cache={}
    def remember(self,p):self.rules.append(p);self.simp_cache.clear();return p
    def instance(self,p,sigma,k):return self.add(('SUBST',p,k,tuple(sigma)))
    def cong(self,f,ps,k):return self.add(('CONG',k,f,tuple(ps)))
    def match(self,pat,t,bindings):
        if pat[0]=='var':
            i=pat[1]
            if i in bindings:return bindings[i]==t
            bindings[i]=t;return True
        if t[0]!='app' or pat[1]!=t[1] or len(pat[2])!=len(t[2]):return False
        return all(self.match(x,y,bindings)for x,y in zip(pat[2],t[2]))
    def simplify(self,t,k,depth=0):
        assert depth<150,'bounded arithmetic rewriting exceeded its depth limit'
        key=(t,k,len(self.rules))
        if key in self.simp_cache:return self.simp_cache[key]
        head=None
        for line in self.rules:
            n,l,r=self.values[line];env={}
            if self.match(l,t,env):
                head=self.instance(line,[env.get(i,Z)for i in range(n)],k);break
        if head is None and t[0]=='app':
            f,args=t[1:]
            if f[0]in('zero','proj','comp'):head=self.add(('DEF',k,f,args))
            elif f[0]=='rec':
                if args[0]==Z:head=self.add(('REC0',k,f,args[1:]))
                elif args[0][0]=='app'and args[0][1]==Succ:head=self.add(('RECS',k,f,args[0][2][0],args[1:]))
        if head is not None:
            rhs=self.values[head][2]
            out=head if rhs==t else self.trans(head,self.simplify(rhs,k,depth+1))
        elif t[0]=='var':out=self.refl(t,k)
        else:
            f,args=t[1:];out=self.cong(f,[self.simplify(x,k,depth+1)for x in args],k)
            rhs=self.values[out][2]
            if rhs!=t:out=self.trans(out,self.simplify(rhs,k,depth+1))
        self.simp_cache[key]=out;return out
    def equal(self,a,b,k):
        p,q=self.simplify(a,k),self.simplify(b,k)
        assert self.values[p][2]==self.values[q][2],('missing arithmetic rewrite',a,b,self.values[p][2],self.values[q][2])
        return self.trans(p,self.sym(q))
    def common_update(self,f,g,w,k,base=None,left_step=None,right_step=None):
        assert k>=2
        expected=source.goodstein_premises(k,f,g,w)
        given=[base,left_step,right_step];proofs=[]
        for eq,known in zip(expected,given):
            if known is None:known=self.equal(eq[1],eq[2],eq[0])
            assert self.values[known]==eq;proofs.append(known)
        return self.add(('GOODSTEIN',k,f,g,w,*proofs))
    def cases(self,f,g,k,base=None,step=None):
        if k==1:
            result=self.cases(f,g,2)
            return self.instance(result,[Var(0),Z],1)
        step_sub=(S(Var(0)),*(Var(i)for i in range(1,k)))
        fs,gs=substitute(f,step_sub),substitute(g,step_sub)
        if step is None:step=self.equal(fs,gs,k)
        update=substitute(fs,(Var(0),*(Var(i)for i in range(2,k+1))))
        return self.common_update(f,g,update,k,base,self.refl(fs,k),step)
    def two_cases(self,f,g):
        basef,baseg=substitute(f,(Z,Var(0))),substitute(g,(Z,Var(0)))
        base=self.cases(basef,baseg,1)
        sf,sg=substitute(f,(S(Var(0)),Var(1))),substitute(g,(S(Var(0)),Var(1)))
        swf,swg=substitute(sf,(Var(1),Var(0))),substitute(sg,(Var(1),Var(0)))
        step_swapped=self.cases(swf,swg,2)
        step=self.instance(step_swapped,[Var(1),Var(0)],2)
        return self.cases(f,g,2,base,step)

def build_source():
    p=Arithmetic();x,y,z=Var(0),Var(1),Var(2);facts={}
    facts['addition_right_zero']=p.remember(p.common_update(A(x,Z),x,S(Var(1)),2))
    facts['addition_right_successor']=p.remember(p.common_update(A(x,S(y)),S(A(x,y)),S(Var(1)),2))
    facts['addition_associative']=p.common_update(A(A(x,y),z),A(x,A(y,z)),S(Var(1)),3)
    facts['subtraction_successor_pair']=p.remember(p.common_update(App(SUB,S(x),S(y)),App(SUB,x,y),P(Var(1)),2))
    facts['subtraction_zero_value']=p.remember(p.common_update(App(SUB,x,Z),Z,P(Var(1)),2))
    facts['subtraction_diagonal']=p.remember(p.common_update(App(SUB,x,x),Z,Var(1),2))
    def f(a,b):return A(a,D(b,a))
    def g(a,b):return A(b,D(a,b))
    facts['max_left_shift']=p.two_cases(f(x,y),A(f(P(x),P(y)),Q(A(x,y))))
    facts['max_right_shift']=p.two_cases(g(x,y),A(g(P(x),P(y)),Q(A(x,y))))
    # The accumulator adds its increment on the left. This orientation makes
    # the invariant use associativity, without requiring addition commutativity.
    hterm=A(Q(A(D(Var(2),Var(0)),D(Var(3),Var(0)))),Var(1))
    phi=Rec(Zero(2),abstract(hterm,4))
    def invariant(fun,shift):
        n,a,b=Var(0),Var(1),Var(2);u,v=D(a,n),D(b,n);acc=App(phi,n,a,b)
        current=A(fun(u,v),acc);constant=fun(a,b)
        shift_at=p.instance(shift,[u,v],3)
        carried=p.cong(ADD,[shift_at,p.refl(acc,3)],3)
        assoc=p.instance(facts['addition_associative'],[fun(P(u),P(v)),Q(A(u,v)),acc],3)
        carried=p.trans(carried,assoc)
        next_term=substitute(current,(S(n),a,b))
        step=p.trans(p.equal(next_term,p.values[carried][2],3),p.sym(carried))
        return p.common_update(current,constant,Var(1),3,left_step=step)
    lf=invariant(f,facts['max_left_shift']);rg=invariant(g,facts['max_right_shift'])
    facts['left_common_accumulator']=lf;facts['right_common_accumulator']=rg
    # Specialize the accumulator index to b. Both residual expressions reduce
    # to (a minus b)+phi(b,a,b), using the proved subtraction diagonal equation.
    left_at=p.instance(lf,[y,x,y],2);right_at=p.instance(rg,[y,x,y],2)
    common=p.equal(p.values[left_at][1],p.values[right_at][1],2)
    result=p.trans(p.sym(left_at),p.trans(common,right_at))
    assert p.values[result]==(2,f(x,y),g(x,y))
    facts['literal_max_identity']=result
    return p,facts,phi

class BoundedMaxCompiler(EquationCompiler):
    """Local 120k-node/100k-row cap; schemas and proof operations unchanged."""
    def __init__(self):
        super().__init__()
        class LocalArena:
            def __init__(arena,old):arena.nodes=old.nodes;arena.ids=old.ids
            def put(arena,op,*xs):
                node=(op,*xs)
                if node not in arena.ids:
                    assert len(arena.nodes)<120000,'local max certificate node cap'
                    arena.ids[node]=len(arena.nodes);arena.nodes.append(node)
                return arena.ids[node]
        self.a=LocalArena(self.a)
    def emit(self,row,value):
        if value in self.memo:return self.memo[value]
        assert len(self.rows)<100000,'local max certificate proof cap'
        self.rows.append(row);self.values.append(value);self.memo[value]=len(self.rows)-1
        return len(self.rows)-1

def main():
    src,facts,phi=build_source();root=Path(__file__).parent
    source_artifact={'format':'PRA-equation-source-v1','proof':src.rows,'equations':src.values,'conclusions':facts,'accumulator':phi,'scope':'Every equation checked by exact source rules. Literal equality, no assumed arithmetic lemmas.'}
    (root/'pra12-max-source.json').write_text(json.dumps(source_artifact,separators=(',',':'))+'\n')
    report={'status':'PASS_EXACT_SOURCE_PROOF','source_rows':len(src.rows),'source_bytes':(root/'pra12-max-source.json').stat().st_size,'facts':list(facts)}
    if '--compile' in sys.argv:
        p=BoundedMaxCompiler();rows=p.compile(src.rows)
        result=p.save(root/'pra12-max-identity.json',{name:rows[i]for name,i in facts.items()},{'source_rows':src.rows,'source_equations':src.values,'conclusion_source_lines':facts,'accumulator':phi})
        report['compiled']=result
    (root/'pra12-max-report.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report,indent=2))
if __name__=='__main__':main()
