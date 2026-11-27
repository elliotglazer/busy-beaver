"""Closed Boolean defect invariant for the actual primitive-recursive witness.
This module supplies real zero and successor derivations to Goodstein. It does
not assume either the induction conclusion or a Boolean witness axiom.
"""
from pathlib import Path
import json,sys
from pra12_witness_recurrence import witness_recurrence
from pra12_boolean_cases import B,Not,And,Or,Imp,prove_identity
from pra12_boolean_instantiation import instantiate_identity
from pra12_boolean import SourceProof,NZ,AND,IMP,Z,O
from pra12_compiler import App,Var,Succ,substitute
from pra12_equality_guard import GuardCompiler,append_source
import pra12_equations as source
N=lambda t:App(NZ,t)
A=lambda a,b:App(AND,a,b)


def witness_defect(formula,k):
    p,facts,d=witness_recurrence(formula,k)
    n=Var(0);params=tuple(Var(i)for i in range(1,k));bit=d['predicate'];persistent=d['persistent']
    next_sigma=(App(Succ,n),*params)
    zero_sigma=(Z,*params)
    b0=substitute(bit,zero_sigma);bn=substitute(bit,next_sigma)
    r=A(b0,A(N(bit),N(persistent)))
    bool0=p.add(('SUBST',facts['predicate_booleanity'],k,zero_sigma))
    booln=p.add(('SUBST',facts['predicate_booleanity'],k,next_sigma))
    # Base r(0,parameters)=0. No simplification of the user's PR predicate.
    drop=(Z,*(Var(i)for i in range(k-1)))
    base_bit=substitute(bit,drop);base_persistent=substitute(persistent,drop)
    base_bool=p.add(('SUBST',facts['predicate_booleanity'],k-1,drop))
    base_db=p.add(('SUBST',facts['persistent_booleanity'],k-1,drop))
    base_l,base_r=And(B(0),And(Not(B(0)),Not(B(1)))),('false',)
    bp,be,_=prove_identity(base_l,base_r,2)
    base=instantiate_identity(p,bp.rows,be,base_l,base_r,2,(base_bit,base_persistent),(base_bool,base_db),k-1)
    assert p.values[base]==(k-1,substitute(r,drop),Z)
    # Replace D(Sn) by the actual checked recurrence, then instantiate defect.
    dstep=facts['persistent_recurrence']
    negstep=p.add(('CONG',k,NZ,(dstep,)))
    inner=p.add(('CONG',k,AND,(p.refl(N(bn),k),negstep)))
    carried=p.add(('CONG',k,AND,(p.refl(b0,k),inner)))
    # Factor the unchanged b(0) out of the Boolean case split. Only three
    # Boolean inputs remain; AND associativity holds for arbitrary naturals.
    dd,bb,nn=B(0),B(1),B(2)
    left=And(Not(nn),Not(Or(dd,And(bb,Not(nn)))))
    right=And(And(Not(bb),Not(dd)),Not(nn))
    sp,se,_=prove_identity(left,right,3)
    core=instantiate_identity(p,sp.rows,se,left,right,3,(persistent,bit,bn),(facts['persistent_booleanity'],facts['predicate_booleanity'],booln),k)
    actual=p.add(('CONG',k,AND,(p.refl(b0,k),core)))
    ap=SourceProof(3);x,y,z=Var(0),Var(1),Var(2)
    al,ar=A(A(x,y),z),A(x,A(y,z))
    a0=ap.normal_equation(substitute(al,(Z,Var(0),Var(1))),substitute(ar,(Z,Var(0),Var(1))),2)
    asl,asr=substitute(al,(App(Succ,x),y,z)),substitute(ar,(App(Succ,x),y,z))
    astep=ap.normal_equation(asl,asr,3)
    au=substitute(asl,(Var(0),Var(2),Var(3)))
    ae=ap.add(('GOODSTEIN',3,al,ar,au,a0,ap.refl(asl,3),astep))
    assoc=append_source(p,ap.rows)[ae]
    assoc=p.add(('SUBST',assoc,k,(b0,A(N(bit),N(persistent)),N(bn))))
    step=p.trans(carried,p.trans(actual,p.sym(assoc)))
    update=A(Var(1),N(substitute(bn,(Var(0),*(Var(i)for i in range(2,k+1))))))
    # AND(0,t)=0 is proved from its actual definition, then substituted.
    trivial=SourceProof(1)
    zero_law=trivial.normal_equation(A(Z,Var(0)),Z,1)
    copied=append_source(p,trivial.rows)[zero_law]
    third=p.add(('SUBST',copied,k,(N(bn),)))
    out=p.add(('GOODSTEIN',k,r,Z,update,base,step,third))
    assert p.values[out]==(k,r,Z)
    # Convert zero defect into the universal Boolean witness implication.
    left=Imp(And(B(0),Not(B(1))),B(2))
    right=Not(And(B(0),And(Not(B(1)),Not(B(2)))))
    ip,ie,_=prove_identity(left,right,3)
    to_neg=instantiate_identity(p,ip.rows,ie,left,right,3,(b0,bit,persistent),(bool0,facts['predicate_booleanity'],facts['persistent_booleanity']),k)
    negzero=p.add(('CONG',k,NZ,(out,)))
    nzero=p.normal_equation(N(Z),O,k)
    final=p.trans(to_neg,p.trans(negzero,nzero))
    universal=App(IMP,A(b0,N(bit)),persistent)
    assert p.values[final]==(k,universal,O)
    facts.update(defect_base=base,defect_step=step,defect_zero=out,universal_witness=final)
    d.update(defect=r,defect_update=update,universal_witness=universal,endpoint_source_line=final,conclusion_source_lines=facts)
    return p,facts,d


def slice_source(rows,roots):
    """Retain exactly referenced source derivations, preserving rule meanings."""
    def dependencies(row):
        tag=row[0]
        if tag=='SYM':return row[1:2]
        if tag=='TRANS':return row[1:3]
        if tag=='CONG':return row[3]
        if tag=='SUBST':return row[1:2]
        if tag=='GOODSTEIN':return row[5:8]
        return ()
    keep=set();pending=list(roots)
    while pending:
        i=pending.pop()
        assert type(i)is int and 0<=i<len(rows)
        if i in keep:continue
        keep.add(i);pending.extend(dependencies(rows[i]))
    result=[];mapping={}
    for i in sorted(keep):
        row=rows[i];tag=row[0]
        if tag=='SYM':new=(tag,mapping[row[1]])
        elif tag=='TRANS':new=(tag,mapping[row[1]],mapping[row[2]])
        elif tag=='CONG':new=(*row[:3],tuple(mapping[j]for j in row[3]))
        elif tag=='SUBST':new=(tag,mapping[row[1]],*row[2:])
        elif tag=='GOODSTEIN':new=(*row[:5],*(mapping[j]for j in row[5:]))
        else:new=row
        mapping[i]=len(result);result.append(new)
    original=source.check(rows);actual=source.check(result)
    for i in roots:assert actual[mapping[i]]==original[i]
    return result,mapping


if __name__=='__main__':
    p,facts,d=witness_defect(('eq',Var(0),Var(1)),2)
    original_rows=len(p.rows)
    wanted={'universal_witness':facts['universal_witness']}
    rows,mapping=slice_source(p.rows,list(wanted.values()))
    facts={name:mapping[i]for name,i in wanted.items()}
    d.update(source_rows=rows,source_equations=source.check(rows),conclusion_source_lines=facts,endpoint_source_line=facts['universal_witness'])
    root=Path(__file__).parent
    source_path=root/'pra12-witness-defect-source.json'
    source_path.write_text(json.dumps(d,separators=(',',':'))+'\n')
    result={'status':'PASS_SOURCE_WITNESS_DEFECT','source_rows_before_slice':original_rows,'source_rows':len(rows),'source_bytes':source_path.stat().st_size,'scope':'Actual universal Boolean witness implication, with closed source derivation uniform in formula syntax. Full first-order proof translation remains separate.'}
    if '--compile'in sys.argv:
        target=GuardCompiler()
        try:
            proofs=target.compile(rows)
        except AssertionError as error:
            result['bounded_compilation']='STOPPED: '+str(error)
            result['compiled_rows_before_stop']=len(target.rows)
            result['compiled_nodes_before_stop']=len(target.a.nodes)
        else:
            result['compiled']=target.save(root/'pra12-witness-defect.json',{name:proofs[i]for name,i in facts.items()},d)
    (root/'pra12-witness-defect-report.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result,indent=2))
