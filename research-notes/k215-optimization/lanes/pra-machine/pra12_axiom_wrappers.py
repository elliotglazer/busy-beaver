"""Exact Booleanized successor and PR defining-axiom wrappers.
Every premise is an actual earlier equation proof. These wrappers do not
assume that a source axiom is already compilable.
"""
from pathlib import Path
import json,sys
from pra12_boolean import SourceProof,NZ,ADD,SUB,EQ,IMP,Z,O,booleanize
from pra12_boolean_substitution import boolean_substitution
from pra12_boolean_normalization import formula_boolean
from pra12_boolean_cases import B,Imp,prove_identity
from pra12_boolean_instantiation import instantiate_identity
from pra12_equality_guard import append_source,GuardCompiler
from pra12_witness_defect import slice_source
from pra12_compiler import App,Var,Succ,Zero,Comp,Proj
import pra12_equations as source
ROOT=Path(__file__).parent
N=lambda t:App(NZ,t)


def freeze(x):return tuple(freeze(y)for y in x)if isinstance(x,list)else x


def prepare_reflexivity(p):
    if hasattr(p,'actual_equality_reflexivity'):return p.actual_equality_reflexivity
    cert=json.loads((ROOT/'pra12-equality-prerequisites.json').read_text())
    rows=[freeze(r)for r in cert['definitions']['source_rows']]
    mapping=append_source(p,rows)
    p.actual_equality_reflexivity=mapping[cert['definitions']['conclusion_source_lines']['equality_reflexive']]
    assert p.values[p.actual_equality_reflexivity]==(1,App(EQ,Var(0),Var(0)),O)
    return p.actual_equality_reflexivity


def literal_to_boolean(p,k,left,right,line):
    assert type(line)is int and 0<=line<len(p.values)
    assert p.values[line]==(k,left,right),'actual literal equation required'
    refl=p.add(('SUBST',prepare_reflexivity(p),k,(left,)))
    replace=p.add(('CONG',k,EQ,(p.refl(left,k),line)))
    equality_one=p.trans(p.sym(replace),refl)
    commute=boolean_substitution(p,('eq',Var(0),Var(1)),2,(left,right),k)
    out=p.trans(p.sym(commute),equality_one)
    assert p.values[out]==(k,booleanize(('eq',left,right)),O)
    return out


def defining_axiom(p,row):
    assert isinstance(row,tuple) and row[0]in('DEF','REC0','RECS'),'exact defining equation row required'
    line=p.add(row);k,left,right=p.values[line]
    return literal_to_boolean(p,k,left,right,line)


def successor_axioms():
    p=SourceProof(2);x,y=Var(0),Var(1);sx,sy=App(Succ,x),App(Succ,y)
    separation=('not',('eq',sx,Z))
    sep=p.normal_equation(booleanize(separation),O,1)
    cert=json.loads((ROOT/'pra12-equality-prerequisites.json').read_text())
    mapping=append_source(p,[freeze(r)for r in cert['definitions']['source_rows']])
    pair=mapping[cert['definitions']['conclusion_source_lines']['subtraction_successor_pair']]
    swapped=p.add(('SUBST',pair,2,(y,x)))
    sum_eq=p.add(('CONG',2,ADD,(pair,swapped)))
    neg_eq=p.add(('CONG',2,NZ,(sum_eq,)))
    lhs,rhs=App(EQ,sx,sy),App(EQ,x,y)
    left_raw=N(App(ADD,App(SUB,sx,sy),App(SUB,sy,sx)))
    right_raw=N(App(ADD,App(SUB,x,y),App(SUB,y,x)))
    literal=p.trans(p.normal_equation(lhs,left_raw,2),p.trans(neg_eq,p.sym(p.normal_equation(rhs,right_raw,2))))
    change=p.add(('CONG',2,IMP,(literal,p.refl(rhs,2))))
    _,boolean=formula_boolean(p,('eq',x,y),2)
    law=Imp(B(0),B(0));q,qe,_=prove_identity(law,('true',),1)
    diagonal=instantiate_identity(p,q.rows,qe,law,('true',),1,(rhs,),(boolean,),2)
    inj=p.trans(change,diagonal)
    injectivity=('imp',('eq',sx,sy),('eq',x,y))
    assert p.values[inj]==(2,booleanize(injectivity),O)
    return p,{'successor_separation':sep,'successor_injectivity':inj},{'separation_formula':separation,'injectivity_formula':injectivity}


def definition_examples():
    p=SourceProof(2);x,y=Var(0),Var(1)
    comp=Comp(2,Succ,Proj(2,0))
    rows={'nullary_zero':('DEF',1,Zero(0),()),'composition':('DEF',2,comp,(x,y)),'addition_base':('REC0',2,ADD,(y,)),'addition_step':('RECS',2,ADD,x,(y,))}
    facts={};equations={}
    for name,row in rows.items():
        facts[name]=defining_axiom(p,row)
        equations[name]=source.check([row])[0]
    try:literal_to_boolean(p,2,x,y,p.refl(x,2))
    except AssertionError:pass
    else:raise AssertionError('mismatched actual equation accepted')
    try:defining_axiom(p,('REFL',2,x))
    except AssertionError:pass
    else:raise AssertionError('nondefinition presented as defining axiom')
    return p,facts,{'defining_rows':rows,'defining_equations':equations}


if __name__=='__main__':
    p,facts,d=definition_examples()if '--definitions'in sys.argv else successor_axioms()
    name='pra12-defining-axioms'if '--definitions'in sys.argv else'pra12-successor-axioms'
    rows,mapping=slice_source(p.rows,list(facts.values()));facts={n:mapping[i]for n,i in facts.items()}
    d.update(source_rows=rows,source_equations=source.check(rows),conclusion_source_lines=facts)
    target=GuardCompiler();proofs=target.compile(rows)
    result=target.save(ROOT/(name+'.json'),{n:proofs[i]for n,i in facts.items()},d)
    result.update(source_rows=len(rows),scope='Exact Booleanized source axioms from actual defining and arithmetic proofs; no assumed axiom compilation.')
    (ROOT/(name+'-report.json')).write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result,indent=2))
