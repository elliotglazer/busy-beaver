"""Exact consequences of the frozen joint-successor subtraction axioms."""
from pathlib import Path
import json
from sum_induction import Build


def main():
    p=Build();C,P=p.C,p.P;L,R,Z,S,I,A,D,N=p.L,p.R,p.Z,p.S,p.I,p.ADD,p.SUB,p.N
    old=p.import_facts(Path(__file__).parent/'sum-fragments.json',['addition_left_zero'])
    facts={};keep=C(L,R)
    # The induction variable is n; the remaining pair holds a,b.
    a,b=C(L,R),C(R,R)
    shift_f=C(D,P(C(A,P(a,L)),C(A,P(b,L))))
    shift_g=C(D,R)
    facts['subtraction_shift']=p.induct(shift_f,shift_g,keep)
    facts['subtraction_add_cancel']=p.induct(C(D,P(C(A,P(R,L)),L)),R,keep)
    facts['subtraction_bounded_zero']=p.induct(C(D,P(L,C(A,P(R,L)))),Z,keep)
    # Every input is its predecessor plus its positive indicator.
    pred=C(D,P(I,p.one))
    dec_g=C(A,P(C(pred,L),C(N,C(N,L))))
    facts['predecessor_decomposition']=p.cases(L,dec_g,
        p.prove(C(L,p.B),C(dec_g,p.B)),p.prove(C(L,p.T),C(dec_g,p.T)))
    mul=p.SUM(Z,R)
    mul_zero=p.ax(6,Z,R)
    # SUM(Z,R)(1,x)=0+x=x; use the already proved left-zero equation.
    one_lhs=C(mul,P(p.one,I))
    one_step=p.inst(p.ax(7,Z,R),p.B)
    one_step=p.trans(p.same(one_lhs,p.eq(one_step)[0]),one_step)
    clear=p.canonical_eq(p.right(A,p.pair_cong(mul_zero,p.refl(I))))
    # Align the noncanonical SUM(B) occurrence explicitly.
    one_step=p.trans(one_step,p.same(p.eq(one_step)[1],p.eq(clear)[0]))
    one_step=p.trans(one_step,clear)
    mul_one=p.trans(one_step,old['addition_left_zero'])
    facts['multiplication_one_left']=mul_one
    # N(n)*n=0, using only zero/successor cases and these two SUM equations.
    ann=C(mul,P(C(N,L),L))
    zero=p.normalize(C(ann,p.B))
    at_zero=p.inst(mul_one,Z)
    zero=p.trans(zero,p.same(p.eq(zero)[1],p.eq(at_zero)[0]))
    zero=p.trans(zero,at_zero)
    zero=p.trans(zero,p.sym(p.prove(C(Z,p.B),Z)))
    step=p.normalize(C(ann,p.T))
    at_step=p.inst(mul_zero,C(S,L))
    step=p.trans(step,p.same(p.eq(step)[1],p.eq(at_step)[0]))
    step=p.trans(step,at_step)
    step=p.trans(step,p.sym(p.prove(C(Z,p.T),Z)))
    facts['zero_test_annihilation']=p.cases(ann,Z,zero,step)
    # Ordinary subtraction recursion when the minuend is an explicit sum b+c.
    # This uses shift/cancellation, not an assumed global comparison principle.
    left_one=p.induct(C(A,P(p.one,L)),C(S,L),C(S,keep))
    left_succ=p.induct(C(A,P(C(S,R),L)),C(S,C(A,P(R,L))),C(S,keep))
    shift=p.inst(facts['subtraction_shift'],P(L,P(R,p.one)))
    rewrite=p.canonical_eq(p.right(D,p.pair_cong(p.refl(C(A,P(R,L))),left_one)))
    lhs_value=p.trans(p.sym(rewrite),shift)
    rhs_value=p.canonical_eq(p.right(pred,facts['subtraction_add_cancel']))
    positive=p.trans(lhs_value,p.sym(rhs_value))
    positive_lhs=C(D,P(C(A,P(R,L)),C(S,L)))
    positive_rhs=C(pred,C(D,P(C(A,P(R,L)),L)))
    positive=p.trans(p.same(positive_lhs,p.eq(positive)[0]),
        p.trans(positive,p.same(p.eq(positive)[1],positive_rhs)))
    facts['ordinary_subtraction_on_positive_cone']=positive
    # The complementary case where the subtrahend is an explicit sum a+c.
    bound=p.inst(facts['subtraction_bounded_zero'],P(L,C(S,R)))
    rewrite=p.canonical_eq(p.right(D,p.pair_cong(p.refl(L),left_succ)))
    lhs_zero=p.trans(p.sym(rewrite),bound)
    rhs_zero=p.right(pred,facts['subtraction_bounded_zero'])
    rhs_zero=p.trans(rhs_zero,p.prove(p.eq(rhs_zero)[1],Z))
    negative=p.trans(lhs_zero,p.sym(p.canonical_eq(rhs_zero)))
    negative_lhs=C(D,P(L,C(S,C(A,P(R,L)))))
    negative_rhs=C(pred,C(D,P(L,C(A,P(R,L)))))
    negative=p.trans(p.same(negative_lhs,p.eq(negative)[0]),
        p.trans(negative,p.same(p.eq(negative)[1],negative_rhs)))
    facts['ordinary_subtraction_on_negative_cone']=negative
    cert={'format':'efa-sum-symbolic-AX-MP-v1','nodes':p.a.nodes,'proof':p.rows,
        'schemas':20,'extra_axioms':[],
        'conclusions':{k:{'line':v,'formula':p.values[v]} for k,v in facts.items()}}
    here=Path(__file__).parent
    (here/'sum-subtraction-fragments.json').write_text(json.dumps(cert,separators=(',',':'))+'\n')
    print(json.dumps({'nodes':len(p.a.nodes),'proof_lines':len(p.rows),'facts':list(facts)}))


if __name__=='__main__':main()
