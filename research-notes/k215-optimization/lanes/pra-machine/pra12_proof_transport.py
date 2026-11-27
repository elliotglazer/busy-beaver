"""Proof transport for universal closure instantiation and theorem-level MP.
This is a checked-input adapter, not a new source-calculus rule. It emits only
existing equation rules and requires actual earlier closed proof derivations.
General quantified first-order proofs still require the Herbrand stage.
"""
from pathlib import Path
import json
from pra12_boolean import SourceProof,IMP,Z,O,booleanize
from pra12_boolean_cases import B,Not,And,Or,Imp,prove_identity
from pra12_boolean_instantiation import instantiate_identity
from pra12_boolean_normalization import formula_boolean
from pra12_boolean_substitution import boolean_substitution
from pra12_witness_recurrence import substitute_formula
from pra12_equality_guard import append_source,GuardCompiler
from pra12_compiler import App,Var
from pra12_boolean import ADD
import pra12_equations as source


def require_proof(p,line,want):
    assert type(line)is int and 0<=line<len(p.values),'missing actual proof'
    assert p.values[line]==want,'wrong actual proof endpoint'


def universal_instance(p,formula,k,sigma,l,line):
    """Instantiate a universally closed QF lemma proved by b_formula=1.
    The adapter represents the universal closure implicitly; it does not
    introduce a Boolean truth value for an unbounded quantified formula.
    """
    require_proof(p,line,(k,booleanize(formula),O))
    commute=boolean_substitution(p,formula,k,sigma,l)
    actual=p.add(('SUBST',line,l,sigma))
    out=p.trans(p.sym(commute),actual)
    mapped=substitute_formula(formula,sigma)
    assert p.values[out]==(l,booleanize(mapped),O)
    return mapped,out


def modus_ponens(p,antecedent,consequent,k,implication,argument):
    a,b=booleanize(antecedent),booleanize(consequent)
    require_proof(p,implication,(k,App(IMP,a,b),O))
    require_proof(p,argument,(k,a,O))
    if not hasattr(p,'imp_one_left'):
        fixed=SourceProof(1)
        end=fixed.normal_equation(App(IMP,O,Var(0)),Var(0),1)
        p.imp_one_left=append_source(p,fixed.rows)[end]
    substituted=p.add(('CONG',k,IMP,(argument,p.refl(b,k))))
    reduce=p.add(('SUBST',p.imp_one_left,k,(b,)))
    to_b=p.trans(substituted,reduce)
    out=p.trans(p.sym(to_b),implication)
    assert p.values[out]==(k,b,O)
    return out


def example():
    p=SourceProof(2);atom=('eq',Var(0),Var(1))
    antecedent=('or',atom,('not',atom))
    consequent=('not',('and',atom,('not',atom)))
    implication=('imp',antecedent,consequent)
    bit,boolean=formula_boolean(p,atom,2)
    em=Or(B(0),Not(B(0)))
    noncontradiction=Not(And(B(0),Not(B(0))))
    ep,ee,_=prove_identity(em,('true',),1)
    em_proof=instantiate_identity(p,ep.rows,ee,em,('true',),1,(bit,),(boolean,),2)
    ip,ie,_=prove_identity(Imp(em,noncontradiction),('true',),1)
    implication_proof=instantiate_identity(p,ip.rows,ie,Imp(em,noncontradiction),('true',),1,(bit,),(boolean,),2)
    sigma=(Z,App(ADD,Var(0),Var(1)))
    mapped_a,instance_a=universal_instance(p,antecedent,2,sigma,2,em_proof)
    mapped_i,instance_i=universal_instance(p,implication,2,sigma,2,implication_proof)
    mapped_b=substitute_formula(consequent,sigma)
    assert mapped_i==('imp',mapped_a,mapped_b)
    result=modus_ponens(p,mapped_a,mapped_b,2,instance_i,instance_a)
    for thunk in (
        lambda:modus_ponens(p,mapped_a,mapped_b,2,instance_i,instance_i),
        lambda:modus_ponens(p,mapped_a,mapped_b,2,instance_i,None),
        lambda:universal_instance(p,antecedent,2,sigma,2,implication_proof)):
        try:thunk()
        except (AssertionError,TypeError):pass
        else:raise AssertionError('wrong or absent premise proof accepted')
    facts={'original_argument':em_proof,'original_implication':implication_proof,'instantiated_argument':instance_a,'instantiated_implication':instance_i,'modus_ponens_conclusion':result}
    d={'antecedent':antecedent,'consequent':consequent,'substitution':sigma,'mapped_antecedent':mapped_a,'mapped_consequent':mapped_b,'source_context':2,'target_context':2,'conclusion_source_lines':facts,'endpoint_source_line':result}
    return p,facts,d


if __name__=='__main__':
    p,facts,d=example();target=GuardCompiler();proofs=target.compile(p.rows)
    d.update(source_rows=p.rows,source_equations=p.values)
    root=Path(__file__).parent;result=target.save(root/'pra12-proof-transport.json',{name:proofs[i]for name,i in facts.items()},d)
    result.update(source_rows=len(p.rows),scope='Two actual logical inference adapters: universal-closure QF instantiation and theorem-level MP. Premise derivations are included; general first-order extraction remains separate.')
    (root/'pra12-proof-transport-report.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result,indent=2))
