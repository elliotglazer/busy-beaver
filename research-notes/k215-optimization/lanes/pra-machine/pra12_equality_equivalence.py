"""Boolean symmetry and transitivity from literal twelve-schema arithmetic.
No equality reflection, quotient equality or external logical axiom is used.
"""
from pathlib import Path
import json,sys
from pra12_max_identity import Arithmetic
from pra12_equality_guard import equality_guard,append_source,GuardCompiler
from pra12_witness_defect import slice_source
from pra12_boolean import ADD,SUB,MUL,EQ,ABS,NZ,AND,IMP,Z,O
from pra12_boolean_normalization import formula_boolean
from pra12_boolean_cases import B,And,Imp,prove_identity
from pra12_boolean_instantiation import instantiate_identity
from pra12_compiler import App,Var,Succ
import pra12_equations as source
N=lambda t:App(NZ,t)
M=lambda a,b:App(MUL,a,b)
A=lambda a,b:App(AND,a,b)
I=lambda a,b:App(IMP,a,b)


def equality_symmetry():
    p=Arithmetic();x,y=Var(0),Var(1)
    p.remember(p.common_update(App(ADD,x,Z),x,App(Succ,Var(1)),2))
    p.remember(p.common_update(App(ADD,x,App(Succ,y)),App(Succ,App(ADD,x,y)),App(Succ,Var(1)),2))
    comm=p.common_update(App(ADD,x,y),App(ADD,y,x),App(Succ,Var(1)),2)
    e,f=App(EQ,x,y),App(EQ,y,x)
    u,v=App(SUB,x,y),App(SUB,y,x)
    swap=p.add(('SUBST',comm,2,(u,v)))
    swap=p.add(('CONG',2,NZ,(swap,)))
    literal=p.trans(p.equal(e,N(App(ADD,u,v)),2),p.trans(swap,p.sym(p.equal(f,N(App(ADD,v,u)),2))))
    change=p.add(('CONG',2,IMP,(p.refl(e,2),p.sym(literal))))
    bit,boolean=formula_boolean(p,('eq',x,y),2);assert bit==e
    left,right=Imp(B(0),B(0)),('true',)
    q,qe,_=prove_identity(left,right,1)
    identity=instantiate_identity(p,q.rows,qe,left,right,1,(e,),(boolean,),2)
    out=p.trans(change,identity)
    assert p.values[out]==(2,I(e,f),O)
    return p,{'literal_equality_symmetry':literal,'boolean_equality_symmetry':out},{}


def elementary_guards():
    p=Arithmetic();x,y,z=Var(0),Var(1),Var(2)
    product=p.cases(M(N(x),y),A(N(x),y),2)
    curry=p.cases(I(x,I(y,z)),I(A(x,y),z),3)
    return p,{'boolean_product_is_and':product,'implication_currying':curry}


def equality_transitivity():
    p,old,d=equality_guard(App(EQ,Var(0),Var(1)),2)
    q,qf=elementary_guards();mapping=append_source(p,q.rows);lemmas={n:mapping[i]for n,i in qf.items()}
    a,b,c=Var(0),Var(1),Var(2)
    ab,bc,ac=App(EQ,a,b),App(EQ,b,c),App(EQ,a,c)
    literal=old['literal_equality_guard']
    assert p.values[literal]==(3,M(ab,ac),M(ab,bc))
    definition=p.add(('DEF',3,EQ,(a,b)))
    def to_and(t):
        base=p.add(('SUBST',lemmas['boolean_product_is_and'],3,(App(ABS,a,b),t)))
        multiply=p.add(('CONG',3,MUL,(definition,p.refl(t,3))))
        conjunction=p.add(('CONG',3,AND,(definition,p.refl(t,3))))
        return p.trans(multiply,p.trans(base,p.sym(conjunction)))
    literal_and=p.trans(p.sym(to_and(ac)),p.trans(literal,to_and(bc)))
    _,bool_ab=formula_boolean(p,('eq',a,b),3)
    _,bool_ac=formula_boolean(p,('eq',a,c),3)
    left,right=Imp(And(B(0),B(1)),B(1)),('true',)
    sp,se,_=prove_identity(left,right,2)
    projection=instantiate_identity(p,sp.rows,se,left,right,2,(ab,ac),(bool_ab,bool_ac),3)
    replace=p.add(('CONG',3,IMP,(p.sym(literal_and),p.refl(ac,3))))
    uncurried=p.trans(replace,projection)
    curried=p.add(('SUBST',lemmas['implication_currying'],3,(ab,bc,ac)))
    out=p.trans(curried,uncurried)
    target=I(ab,I(bc,ac));assert p.values[out]==(3,target,O)
    d.update(transitivity_boolean=target,source_context=3)
    return p,{'boolean_equality_transitivity':out},d


if __name__=='__main__':
    p,facts,d=equality_transitivity()if '--transitivity'in sys.argv else equality_symmetry()
    name='pra12-equality-transitivity'if '--transitivity'in sys.argv else'pra12-equality-symmetry'
    rows,mapping=slice_source(p.rows,list(facts.values()));facts={n:mapping[i]for n,i in facts.items()}
    d.update(source_rows=rows,source_equations=source.check(rows),conclusion_source_lines=facts)
    target=GuardCompiler();proofs=target.compile(rows);root=Path(__file__).parent
    result=target.save(root/(name+'.json'),{n:proofs[i]for n,i in facts.items()},d)
    result.update(source_rows=len(rows),scope='Closed literal and Boolean equality derivations; no logical equality behavior is presumed.')
    (root/(name+'-report.json')).write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result,indent=2))
