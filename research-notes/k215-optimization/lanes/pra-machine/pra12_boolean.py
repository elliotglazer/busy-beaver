"""Syntactic PR Booleanization and a compiled excluded-middle example.
Truth is 1 and falsehood is 0. General formula correctness is an outstanding
proof interface; this file proves the displayed x=0 excluded-middle instance.
"""
from pathlib import Path
import json
from pra12_compiler import Zero,Succ,Proj,Comp,Rec,Var,App,substitute
from pra12_equation_compiler import EquationCompiler
import pra12_equations as source

ONE=Comp(0,Succ,Zero(0))
NZ=Rec(ONE,Zero(2))
PRED=Rec(Zero(0),Proj(2,0))
ADD=Rec(Proj(1,0),Comp(3,Succ,Proj(3,1)))
SUB=Rec(Proj(1,0),Comp(3,PRED,Proj(3,1))) # SUB(n,y)=y minus n, truncated at zero.
MUL=Rec(Zero(1),Comp(3,ADD,Proj(3,1),Proj(3,2)))
COND=Rec(Proj(2,0),Proj(4,3)) # COND(0,a,b)=a; COND(Sn,a,b)=b.
ONE2=Comp(2,Succ,Zero(2))
AND=Comp(2,COND,Proj(2,0),Zero(2),Proj(2,1))
OR=Comp(2,COND,Proj(2,0),Proj(2,1),ONE2)
IMP=Comp(2,COND,Proj(2,0),ONE2,Proj(2,1))
ABS=Comp(2,ADD,Comp(2,SUB,Proj(2,0),Proj(2,1)),Comp(2,SUB,Proj(2,1),Proj(2,0)))
EQ=Comp(2,NZ,ABS)
Z=App(Zero(0));O=App(Succ,Z)

def booleanize(formula):
    tag=formula[0]
    if tag=='false':assert len(formula)==1;return Z
    if tag=='true':assert len(formula)==1;return O
    if tag=='eq':
        assert len(formula)==3;a,b=formula[1:]
        # This explicit syntactic branch is part of the fixed translation.
        # A later generic correctness proof must justify it alongside EQ.
        if b==Z:return App(NZ,a)
        if a==Z:return App(NZ,b)
        return App(EQ,a,b)
    if tag=='not':assert len(formula)==2;return App(NZ,booleanize(formula[1]))
    assert tag in('and','or','imp')and len(formula)==3
    return App({'and':AND,'or':OR,'imp':IMP}[tag],booleanize(formula[1]),booleanize(formula[2]))

class SourceProof:
    def __init__(self,k):self.k=k;self.rows=[];self.values=[];self.memo={};self.cache={}
    def add(self,row):
        out=source.check(self.rows+[row])[-1]
        if out in self.memo:return self.memo[out]
        self.rows.append(row);self.values.append(out);self.memo[out]=len(self.rows)-1
        return len(self.rows)-1
    def refl(self,t,k=None):return self.add(('REFL',self.k if k is None else k,t))
    def sym(self,p):return self.add(('SYM',p))
    def trans(self,p,q):return self.add(('TRANS',p,q))
    def normalize(self,t,k):
        key=(t,k)
        if key in self.cache:return self.cache[key]
        if t[0]=='var':out=self.refl(t,k)
        else:
            f,args=t[1:];tag=f[0];head=None
            if tag in('zero','proj','comp'):
                head=self.add(('DEF',k,f,args))
            elif tag=='rec':
                if args[0]==Z:head=self.add(('REC0',k,f,args[1:]))
                elif args[0][0]=='app'and args[0][1]==Succ:
                    head=self.add(('RECS',k,f,args[0][2][0],args[1:]))
            if head is not None:
                rhs=self.values[head][2]
                out=head if rhs==t else self.trans(head,self.normalize(rhs,k))
            else:
                children=[self.normalize(a,k)for a in args]
                out=self.add(('CONG',k,f,tuple(children)))
                rhs=self.values[out][2]
                if rhs!=t:out=self.trans(out,self.normalize(rhs,k))
        self.cache[key]=out;return out
    def normal_equation(self,a,b,k):
        p,q=self.normalize(a,k),self.normalize(b,k)
        assert self.values[p][2]==self.values[q][2]
        return self.trans(p,self.sym(q))

def example():
    atom=('eq',Var(0),Z);formula=('or',atom,('not',atom));f=booleanize(formula);g=O
    p=SourceProof(2);base=substitute(f,(Z,Var(0)))
    step=substitute(f,(App(Succ,Var(0)),Var(1)))
    pb=p.normal_equation(base,g,1);ps=p.normal_equation(step,g,2)
    # Update ignores the old value: both substituted updates are literally step.
    pr=p.refl(step,2)
    gs=p.add(('GOODSTEIN',2,f,g,step,pb,pr,ps))
    endpoint=p.add(('SUBST',gs,1,(Var(0),Z)))
    return p,formula,f,gs,endpoint

def main():
    source_proof,formula,f,gs,end=example();p=EquationCompiler();proofs=p.compile(source_proof.rows)
    # Keep only two endpoints while retaining the exact source proof and all AX/MP rows.
    facts={'excluded_middle_with_dummy':proofs[gs],'excluded_middle':proofs[end]}
    defs={'source_rows':source_proof.rows,'source_equations':source_proof.values,'formula':formula,'boolean_term':f,'induction_source_line':gs,'endpoint_source_line':end}
    result=p.save(Path(__file__).with_name('pra12-boolean-example.json'),facts,defs)
    result.update(source_lines=len(source_proof.rows),induction_source_line=gs,endpoint_source_line=end,scope='Compiled proof of the exact Boolean translation of (x=0) or not(x=0). Generic Booleanization and first-order proof translation remain separate.')
    Path(__file__).with_name('pra12-boolean-example-report.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result,indent=2))
if __name__=='__main__':main()
