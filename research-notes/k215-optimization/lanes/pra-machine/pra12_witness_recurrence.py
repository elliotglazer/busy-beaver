"""The actual last-downstep witness and its persistent-defect recurrence.
Uniform in an ordinary quantifier-free source formula. All source proofs are
copied and composed; the recursion equation is never supplied as an assumption.
"""
from pathlib import Path
import json
from pra12_boolean import SourceProof,NZ,AND,OR,COND,Z,booleanize
from pra12_boolean_normalization import formula_boolean
from pra12_boolean_cases import B,Or,Select,prove_identity
from pra12_boolean_instantiation import instantiate_identity
from pra12_selector_context import selector_context
from pra12_equality_guard import append_source,GuardCompiler
from pra12_max_identity import abstract,lift_constant
from pra12_compiler import App,Var,Zero,Succ,Rec,substitute
import pra12_equations as source
N=lambda t:App(NZ,t)
S=lambda t:App(Succ,t)


def substitute_formula(formula,sigma):
    tag=formula[0]
    if tag in('false','true'):return formula
    if tag=='eq':return (tag,*(substitute(x,sigma)for x in formula[1:]))
    assert tag in('not','and','or','imp')
    return (tag,*(substitute_formula(x,sigma)for x in formula[1:]))


def through_context(p,t,proofs,k):
    if t[0]=='var':return proofs[t[1]]
    fn,args=t[1:]
    return p.add(('CONG',k,fn,tuple(through_context(p,x,proofs,k)for x in args)))


def unfold_abstract(p,t,m,args,k):
    """Prove application of syntactic abstraction equals literal substitution.
    Function symbols already in t remain opaque, including recursive ones.
    """
    assert len(args)==m and m>=1;source.term(t,m)
    for a in args:source.term(a,k)
    def lifted(f):
        lf=lift_constant(f,m);head=p.add(('DEF',k,lf,tuple(args)))
        if f[0]=='zero':return head
        assert f[0]=='comp' and f[1]==0
        children=tuple(lifted(g)for g in f[3])
        body=p.add(('CONG',k,f[2],children))
        original=p.add(('DEF',k,f,()))
        return p.trans(head,p.trans(body,p.sym(original)))
    def walk(x):
        fn=abstract(x,m)
        if x[0]=='var':return p.add(('DEF',k,fn,tuple(args)))
        old,children=x[1:]
        if not children:return lifted(old)
        head=p.add(('DEF',k,fn,tuple(args)))
        body=p.add(('CONG',k,old,tuple(walk(y)for y in children)))
        return p.trans(head,body)
    out=walk(t)
    assert p.values[out]==(k,App(abstract(t,m),*args),substitute(t,tuple(args)))
    return out


def witness_recurrence(formula,k):
    assert type(k)is int and k>=2
    p=SourceProof(k);n=Var(0);params=tuple(Var(i)for i in range(1,k))
    step_sigma=(S(n),*params)
    next_formula=substitute_formula(formula,step_sigma)
    down_formula=('and',formula,('not',next_formula))
    bit,bit_boolean=formula_boolean(p,formula,k)
    down,down_boolean=formula_boolean(p,down_formula,k)
    lifted_down=substitute(down,(Var(0),*(Var(i)for i in range(2,k+1))))
    update=App(COND,lifted_down,Var(1),Var(0))
    w=Rec(Zero(k-1),abstract(update,k+1))
    current=App(w,n,*params)
    # Literal source recursion, with explicit abstraction/substitution proof.
    rec=p.add(('RECS',k,w,n,params))
    unfold=unfold_abstract(p,update,k+1,(n,current,*params),k)
    step=p.trans(rec,unfold)
    assert p.values[step]==(k,App(w,S(n),*params),App(COND,down,current,n))
    base_rec=p.add(('REC0',k-1,w,tuple(Var(i)for i in range(k-1))))
    base_def=p.add(('DEF',k-1,w[1],tuple(Var(i)for i in range(k-1))))
    base=p.trans(base_rec,base_def)
    persistent=substitute(down,(current,*params))
    persistent_boolean=p.add(('SUBST',down_boolean,k,(current,*params)))
    carried=through_context(p,down,(step,*(p.refl(x,k)for x in params)),k)
    # Copy the actual parameter-aware selector proof for this exact predicate.
    sp,se,_=selector_context(down,k)
    selector=append_source(p,sp.rows)[se]
    selector=p.add(('SUBST',selector,k,(down,current,n,*params)))
    left,right=Select(B(0),B(1),B(0)),Or(B(1),B(0))
    bp,be,_=prove_identity(left,right,2)
    boolean=instantiate_identity(p,bp.rows,be,left,right,2,(down,persistent),(down_boolean,persistent_boolean),k)
    out=p.trans(carried,p.trans(selector,boolean))
    expected_left=substitute(persistent,step_sigma)
    expected_right=App(OR,persistent,down)
    assert p.values[out]==(k,expected_left,expected_right)
    facts={'predicate_booleanity':bit_boolean,'downstep_booleanity':down_boolean,'persistent_booleanity':persistent_boolean,'witness_base':base,'witness_step':step,'persistent_recurrence':out}
    d={'formula':formula,'source_context':k,'predicate':bit,'downstep':down,'witness':w,'update':update,'persistent':persistent,'endpoint_source_line':out,'conclusion_source_lines':facts}
    return p,facts,d


if __name__=='__main__':
    formula=('eq',Var(0),Var(1))
    p,facts,d=witness_recurrence(formula,2)
    target=GuardCompiler();proofs=target.compile(p.rows)
    d.update(source_rows=p.rows,source_equations=p.values)
    root=Path(__file__).parent
    result=target.save(root/'pra12-witness-recurrence.json',{name:proofs[i]for name,i in facts.items()},d)
    result.update(source_rows=len(p.rows),scope='Uniform formula-driven source producer; exact equality-predicate witness recurrence is independently replayable. Final defect induction remains separate.')
    (root/'pra12-witness-recurrence-report.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result,indent=2))
