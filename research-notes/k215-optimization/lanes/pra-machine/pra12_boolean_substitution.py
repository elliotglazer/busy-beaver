"""Literal equality-zero bridges and Booleanization/substitution transport.
SUB(n,y) means truncated y-n. All arithmetic equalities below are proved from
actual recursive definitions and the existing three-premise Goodstein adapter.
"""
from pathlib import Path
import json
from pra12_boolean import SourceProof,NZ,PRED,ADD,SUB,EQ,AND,OR,IMP,Z,booleanize
from pra12_max_identity import Arithmetic
from pra12_equality_guard import append_source,GuardCompiler
from pra12_witness_recurrence import substitute_formula
from pra12_compiler import App,Var,Succ,substitute
import pra12_equations as source
N=lambda t:App(NZ,t)


def zero_bridges():
    p=Arithmetic();x=Var(0)
    add=p.remember(p.common_update(App(ADD,x,Z),x,App(Succ,Var(1)),2))
    # This is x as the SUB recursion index: SUB(x,0)=0, not SUB(0,x)=0.
    sub=p.remember(p.common_update(App(SUB,x,Z),Z,App(PRED,Var(1)),2))
    left=p.equal(App(EQ,Z,x),N(x),1)
    right=p.equal(App(EQ,x,Z),N(x),1)
    facts={'addition_right_zero':add,'zero_subtract_value':sub,'equality_zero_left':left,'equality_zero_right':right}
    return p,facts


def prepare_zero_bridges(p):
    if hasattr(p,'eq_zero_bridges'):return p.eq_zero_bridges
    src,facts=zero_bridges();mapping=append_source(p,src.rows)
    p.eq_zero_bridges={name:mapping[i]for name,i in facts.items()}
    return p.eq_zero_bridges


def boolean_substitution(p,formula,source_context,sigma,target_context):
    """Prove b(formula)[sigma] = b(formula[sigma]) by structural recursion.
    No interpretation of EQ as logical equality is needed for this syntactic
    commutation property, and there are no binders in this quantifier-free API.
    """
    assert type(source_context)is int and source_context>=1
    assert type(target_context)is int and target_context>=1
    assert isinstance(sigma,tuple) and len(sigma)==source_context
    source.term(booleanize(formula),source_context)
    for t in sigma:source.term(t,target_context)
    bridges=prepare_zero_bridges(p)
    def walk(f):
        mapped=substitute_formula(f,sigma)
        left=substitute(booleanize(f),sigma);right=booleanize(mapped)
        tag=f[0]
        if left==right:out=p.refl(left,target_context)
        elif tag=='eq':
            a,b=mapped[1:]
            # The original branch could only change from EQ to a zero branch.
            assert left==App(EQ,a,b)
            if b==Z:name,t='equality_zero_right',a
            else:assert a==Z;name,t='equality_zero_left',b
            out=p.add(('SUBST',bridges[name],target_context,(t,)))
        else:
            assert tag in('not','and','or','imp')
            fn={'not':NZ,'and':AND,'or':OR,'imp':IMP}[tag]
            children=tuple(walk(g)for g in f[1:])
            out=p.add(('CONG',target_context,fn,children))
        assert p.values[out]==(target_context,left,right)
        return out
    return walk(formula)


def example():
    p=SourceProof(2);x,y,z=Var(0),Var(1),Var(2)
    # Both equality-zero orientations change; z retains a two-variable term.
    formula=('imp',('and',('eq',x,y),('eq',y,x)),('eq',z,x))
    sigma=(Z,Var(1),App(ADD,Var(0),Var(1)))
    end=boolean_substitution(p,formula,3,sigma,2)
    d={'formula':formula,'substitution':sigma,'source_context':3,'target_context':2,'mapped_formula':substitute_formula(formula,sigma),'left':substitute(booleanize(formula),sigma),'right':booleanize(substitute_formula(formula,sigma)),'endpoint_source_line':end,'bridge_source_lines':p.eq_zero_bridges}
    # Reject a missing source variable and a term outside the target context.
    for bad in (sigma[:2],(Z,Var(2),Var(0))):
        try:boolean_substitution(p,formula,3,bad,2)
        except (AssertionError,IndexError):pass
        else:raise AssertionError('malformed substitution accepted')
    return p,end,d


if __name__=='__main__':
    p,end,d=example();target=GuardCompiler();proofs=target.compile(p.rows)
    facts={name:proofs[i]for name,i in p.eq_zero_bridges.items()};facts['boolean_substitution']=proofs[end]
    d.update(source_rows=p.rows,source_equations=p.values)
    root=Path(__file__).parent;result=target.save(root/'pra12-boolean-substitution.json',facts,d)
    result.update(source_rows=len(p.rows),scope='Both literal equality-zero bridges and a parameter-carrying structural substitution instance; no reflection or added premises.')
    (root/'pra12-boolean-substitution-report.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result,indent=2))
