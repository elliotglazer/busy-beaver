"""Uniform Booleanity proofs for every quantifier-free formula translation.
All closure facts are imported as actual source proofs. No Booleanity premise
or semantic truth assumption is admitted.
"""
from pathlib import Path
import json
from pra12_boolean import SourceProof,NZ,AND,OR,IMP,EQ,ABS,Z,O,booleanize
from pra12_boolean_cases import B,Not,And,Or,Imp,prove_identity
from pra12_equality_guard import append_source,GuardCompiler
from pra12_compiler import Var,App
import pra12_equations as source

N=lambda t:App(NZ,t)

def prepare(p):
    if hasattr(p,'bool_normalization_lemmas'):return p.bool_normalization_lemmas
    lemmas={}
    formulas={'atom':B(0),'and':And(B(0),B(1)),'or':Or(B(0),B(1)),'imp':Imp(B(0),B(1))}
    for name,formula in formulas.items():
        proof,end,_=prove_identity(Not(Not(formula)),formula,1 if name=='atom'else 2)
        lemmas[name]=append_source(p,proof.rows)[end]
    lemmas['false']=p.normal_equation(N(N(Z)),Z,2)
    lemmas['true']=p.normal_equation(N(N(O)),O,2)
    p.bool_normalization_lemmas=lemmas;return lemmas

def formula_boolean(p,formula,k):
    """Return b and an actual proof N(N(b))=b, for the fixed Booleanizer."""
    lemmas=prepare(p);b=booleanize(formula);source.term(b,k)
    def inst(name,x,y=Z):return p.add(('SUBST',lemmas[name],k,(x,y)))
    def congr(fn,*proofs):return p.add(('CONG',k,fn,tuple(proofs)))
    def nn(proof):return congr(NZ,congr(NZ,proof))
    tag=formula[0]
    if tag in('false','true'):out=inst(tag,Z)
    elif tag=='eq':
        a,c=formula[1:]
        if c==Z:out=inst('atom',a)
        elif a==Z:out=inst('atom',c)
        else:
            expanded=p.add(('DEF',k,EQ,(a,c)))
            atom=inst('atom',App(ABS,a,c))
            out=p.trans(nn(expanded),p.trans(atom,p.sym(expanded)))
    elif tag=='not':
        child=booleanize(formula[1]);out=inst('atom',child)
    else:
        assert tag in('and','or','imp')
        left,lp=formula_boolean(p,formula[1],k);right,rp=formula_boolean(p,formula[2],k)
        fn={'and':AND,'or':OR,'imp':IMP}[tag]
        body=congr(fn,lp,rp)
        uniform=inst(tag,N(left),N(right))
        out=p.trans(p.sym(nn(body)),p.trans(uniform,body))
    assert p.values[out]==(k,N(N(b)),b)
    return b,out

if __name__=='__main__':
    p=SourceProof(2);x,y=Var(0),Var(1)
    formula=('imp',('or',('eq',x,y),('not',('eq',y,Z))),('and',('eq',x,Z),('not',('eq',x,y))))
    b,end=formula_boolean(p,formula,2);lemmas=p.bool_normalization_lemmas
    target=GuardCompiler();proofs=target.compile(p.rows)
    facts={f'closure_{name}':proofs[i]for name,i in lemmas.items()};facts['formula_booleanity']=proofs[end]
    definitions={'source_rows':p.rows,'source_equations':p.values,'closure_source_lines':lemmas,'formula':formula,'boolean_term':b,'endpoint_source_line':end}
    root=Path(__file__).parent;result=target.save(root/'pra12-boolean-normalization.json',facts,definitions)
    result.update(source_rows=len(p.rows),scope='Structural source producer proves Booleanity of the exact translation of any quantifier-free formula; checked artifact includes fixed closure schemas and one composite formula.')
    (root/'pra12-boolean-normalization-report.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result,indent=2))
