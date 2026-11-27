"""Exact original-formula induction witness, consuming actual earlier proofs.
The output is b(U_phi)=1 for the fixed Booleanizer and literal source formula
U_phi. No formula/substitution identification is assumed.
"""
from pathlib import Path
import json
from pra12_witness_defect import witness_defect,slice_source
from pra12_witness_recurrence import substitute_formula
from pra12_boolean_substitution import boolean_substitution
from pra12_boolean import NZ,AND,IMP,Z,O,booleanize
from pra12_compiler import App,Var,Succ
from pra12_equality_guard import GuardCompiler
import pra12_equations as source
N=lambda t:App(NZ,t)


def induction_witness(formula,k):
    p,facts,d=witness_defect(formula,k)
    n=Var(0);params=tuple(Var(i)for i in range(1,k))
    w=App(d['witness'],n,*params)
    zero=(Z,*params);at_w=(w,*params);after_w=(App(Succ,w),*params)
    phi_zero=substitute_formula(formula,zero)
    phi_w=substitute_formula(formula,at_w)
    phi_after_w=substitute_formula(formula,after_w)
    exact=('imp',('and',phi_zero,('not',formula)),('and',phi_w,('not',phi_after_w)))
    exact_boolean=booleanize(exact)
    # Each equation is an actual source derivation, including EQ-zero branches.
    zero_proof=boolean_substitution(p,formula,k,zero,k)
    w_proof=boolean_substitution(p,formula,k,at_w,k)
    after_w_proof=boolean_substitution(p,formula,k,after_w,k)
    antecedent=p.add(('CONG',k,AND,(zero_proof,p.refl(N(d['predicate']),k))))
    neg_consequent=p.add(('CONG',k,NZ,(after_w_proof,)))
    consequent=p.add(('CONG',k,AND,(w_proof,neg_consequent)))
    transport=p.add(('CONG',k,IMP,(antecedent,consequent)))
    literal=facts['universal_witness']
    assert p.values[transport]==(k,p.values[literal][1],exact_boolean)
    out=p.trans(p.sym(transport),literal)
    assert p.values[out]==(k,exact_boolean,O)
    d.update(induction_formula=exact,induction_boolean=exact_boolean,source_context=k,endpoint_source_line=out)
    return p,out,d


if __name__=='__main__':
    p,end,d=induction_witness(('eq',Var(0),Var(1)),2)
    rows,mapping=slice_source(p.rows,[end]);end=mapping[end]
    d.update(source_rows=rows,source_equations=source.check(rows),endpoint_source_line=end,conclusion_source_lines={'exact_induction_witness':end})
    target=GuardCompiler();proofs=target.compile(rows)
    root=Path(__file__).parent
    result=target.save(root/'pra12-induction-witness.json',{'exact_induction_witness':proofs[end]},d)
    result.update(source_rows=len(rows),scope='Uniform source compiler for the exact U_phi schema. This closed instance is independently replayable; unrestricted first-order extraction remains separate.')
    (root/'pra12-induction-witness-report.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result,indent=2))
