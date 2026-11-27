"""Booleanized equality prerequisites and unary-context congruence.
The literal equality guard is consumed as an actual source derivation. No
arithmetic equality reflection, cancellation or extra axiom is used.
"""
from pathlib import Path
import json,sys
from pra12_max_identity import Arithmetic
from pra12_equality_guard import equality_guard,append_source,GuardCompiler
from pra12_witness_defect import slice_source
from pra12_boolean import NZ,PRED,SUB,MUL,EQ,ABS,IMP,COND,Z,O
from pra12_compiler import App,Var,Succ,substitute
import pra12_equations as source
N=lambda x:App(NZ,x)
M=lambda x,y:App(MUL,x,y)


def equality_prerequisites():
    p=Arithmetic();x,y,z=Var(0),Var(1),Var(2)
    pair=p.remember(p.common_update(App(SUB,App(Succ,x),App(Succ,y)),App(SUB,x,y),App(PRED,Var(1)),2))
    diagonal=p.remember(p.common_update(App(SUB,x,x),Z,Var(1),2))
    reflexive=p.equal(App(EQ,x,x),O,1)
    b=N(x)
    left=App(EQ,M(b,y),M(b,z));right=App(IMP,b,App(EQ,y,z))
    conditional=p.cases(left,right,3)
    return p,{'subtraction_successor_pair':pair,'subtraction_diagonal':diagonal,'equality_reflexive':reflexive,'guarded_product_equality':conditional}


def equality_context(f,m):
    p,old,d=equality_guard(f,m)
    q,qfacts=equality_prerequisites();mapping=append_source(p,q.rows)
    facts={name:mapping[i]for name,i in qfacts.items()}
    k=m+1;a,b=Var(0),Var(1);params=tuple(Var(i)for i in range(2,k))
    fa,fb=substitute(f,(a,*params)),substitute(f,(b,*params))
    e=App(EQ,a,b);absolute=App(ABS,a,b);raw=N(absolute)
    guard=old['literal_equality_guard']
    lhs,rhs=M(e,fa),M(e,fb)
    assert p.values[guard]==(k,lhs,rhs)
    # EQ(lhs,rhs)=1 follows from the literal guard and proved EQ(lhs,lhs)=1.
    refl=p.add(('SUBST',facts['equality_reflexive'],k,(lhs,)))
    replace=p.add(('CONG',k,EQ,(p.refl(lhs,k),guard)))
    product_one=p.trans(p.sym(replace),refl)
    # Instantiate the actual Boolean N(z) product identity, then account for
    # the exact EQ(a,b)=N(ABS(a,b)) definition on both sides.
    conditional=p.add(('SUBST',facts['guarded_product_equality'],k,(absolute,fa,fb)))
    edef=p.add(('DEF',k,EQ,(a,b)))
    left_mul=p.add(('CONG',k,MUL,(edef,p.refl(fa,k))))
    right_mul=p.add(('CONG',k,MUL,(edef,p.refl(fb,k))))
    left_change=p.add(('CONG',k,EQ,(left_mul,right_mul)))
    right_change=p.add(('CONG',k,IMP,(edef,p.refl(App(EQ,fa,fb),k))))
    bridge=p.trans(left_change,p.trans(conditional,p.sym(right_change)))
    out=p.trans(p.sym(bridge),product_one)
    target=App(IMP,e,App(EQ,fa,fb))
    assert p.values[out]==(k,target,O)
    d.update(source_context=k,congruence_boolean=target,endpoint_source_line=out)
    return p,out,d


if __name__=='__main__':
    root=Path(__file__).parent
    if '--context'in sys.argv:
        f=App(COND,Var(1),Var(0),App(Succ,Var(0)))
        p,end,d=equality_context(f,2);wanted={'context_equality_congruence':end};name='pra12-equality-congruence'
    else:
        p,wanted=equality_prerequisites();d={};name='pra12-equality-prerequisites'
    rows,mapping=slice_source(p.rows,list(wanted.values()))
    wanted={n:mapping[i]for n,i in wanted.items()}
    d.update(source_rows=rows,source_equations=source.check(rows),conclusion_source_lines=wanted)
    if '--context'in sys.argv:d['endpoint_source_line']=wanted['context_equality_congruence']
    target=GuardCompiler();proofs=target.compile(rows)
    result=target.save(root/(name+'.json'),{n:proofs[i]for n,i in wanted.items()},d)
    result.update(source_rows=len(rows),scope='Literal equality prerequisites and, when selected, Booleanized arbitrary-context congruence. Actual earlier proofs consumed; no new premises.')
    (root/(name+'-report.json')).write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result,indent=2))
