"""Instantiate a proved finite Boolean identity at arbitrary proved Boolean terms.
Only source substitution and congruence are used. Actual Booleanity derivations
must already be present; missing or mismatched proofs are rejected.
"""
from pathlib import Path
import json
from pra12_boolean import SourceProof,NZ,AND,OR,IMP,COND,Z,O
from pra12_boolean_cases import B,Or,Select,translate,prove_identity
from pra12_boolean_normalization import formula_boolean
from pra12_equality_guard import append_source,GuardCompiler
from pra12_compiler import App,Var,substitute
import pra12_equations as source
N=lambda t:App(NZ,t)


def instantiate_identity(p,rows,endpoint,left,right,atoms,terms,boolean_proofs,k):
    assert type(atoms)is int and 0<=atoms<=4
    assert len(terms)==len(boolean_proofs)==atoms
    for t,line in zip(terms,boolean_proofs):
        source.term(t,k)
        assert type(line)is int and 0<=line<len(p.values),'missing Booleanity derivation'
        assert p.values[line]==(k,N(N(t)),t),'wrong Booleanity derivation'
    equations=source.check(rows);ctx=max(2,atoms)
    assert type(endpoint)is int and 0<=endpoint<len(equations)
    assert equations[endpoint]==(ctx,translate(left,atoms),translate(right,atoms))
    copied=append_source(p,rows)[endpoint]
    sigma=tuple(N(t)for t in terms)+(Z,)*(ctx-atoms)
    actual=p.add(('SUBST',copied,k,sigma))
    def transport(tree):
        tag=tree[0]
        if tag=='atom':return boolean_proofs[tree[1]]
        if tag in('true','false'):return p.refl(O if tag=='true'else Z,k)
        fn={'not':NZ,'and':AND,'or':OR,'imp':IMP,'select':COND}[tag]
        children=tuple(transport(t)for t in tree[1:])
        return p.add(('CONG',k,fn,children))
    lp,rp=transport(left),transport(right)
    assert p.values[actual][1]==p.values[lp][1]
    assert p.values[actual][2]==p.values[rp][1]
    out=p.trans(p.sym(lp),p.trans(actual,rp))
    return out


def example():
    p=SourceProof(2);x,y=Var(0),Var(1)
    d_formula=('and',('eq',x,Z),('not',('eq',y,Z)))
    old_formula=('or',('eq',x,Z),('eq',y,Z))
    delta,db=formula_boolean(p,d_formula,2)
    old,ob=formula_boolean(p,old_formula,2)
    left,right=Select(B(0),B(1),B(0)),Or(B(1),B(0))
    proof,end,_=prove_identity(left,right,2)
    out=instantiate_identity(p,proof.rows,end,left,right,2,(delta,old),(db,ob),2)
    assert p.values[out]==(2,App(COND,delta,old,delta),App(OR,old,delta))
    # Neither a wrong actual proof nor an omitted proof is accepted.
    rejected=[]
    for bad in ((ob,db),(db,None)):
        try:instantiate_identity(p,proof.rows,end,left,right,2,(delta,old),bad,2)
        except (AssertionError,TypeError):rejected.append(True)
        else:raise AssertionError('bad Booleanity proof accepted')
    return p,out,{'delta_formula':d_formula,'old_formula':old_formula,'delta':delta,'old':old,'booleanity_source_lines':[db,ob],'endpoint_source_line':out,'negative_wrong_or_missing_booleanity_rejected':all(rejected)}

if __name__=='__main__':
    p,end,d=example();target=GuardCompiler();proofs=target.compile(p.rows)
    d.update(source_rows=p.rows,source_equations=p.values)
    root=Path(__file__).parent;result=target.save(root/'pra12-boolean-instantiation.json',{'compound_selector_update':proofs[end]},d)
    result.update(source_rows=len(p.rows),scope='Generic checked-input source constructor plus a closed compound-predicate selector-update instance. No Booleanity premises.')
    (root/'pra12-boolean-instantiation-report.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result,indent=2))
