"""Representative transport for bounded formulas, with checked premises."""
from sum_quantifiers import Quantifiers,save,HERE


def main():
    p=Quantifiers();a,b,x=p.coords
    common=p.import_facts(HERE/'sum-quotient-arithmetic.json.gz',
        ['equality_addition_common'])['equality_addition_common']
    numeric=p.liftSub(p.refl(p.eqfn(a,b)),common)
    numeric=p.trans(numeric,p.prove(p.eq(numeric)[1],p.Z))
    predicate_guard=p.negate_guard(numeric,p.plus(a,x),p.plus(b,x),p.mismatch(a,b))
    raw=p.plus(p.L,p.R)
    bound=p.quantifier_bound(raw,predicate_guard,universal=True)
    # Parameter representatives for exists i<n, i+a=0 versus i+b=0.
    pa,pb=p.cp(p.L,p.R),p.cp(p.R,p.R)
    raw_left,raw_right=p.plus(p.L,pa),p.plus(p.L,pb)
    turn=p.liftN(p.mismatch_cong(p.commute_at(p.L,pa),p.commute_at(p.L,pb)))
    inner=p.trans(turn,p.add_invariant(pa,pb,p.L))
    numeric=p.liftSub(p.refl(p.eqfn(pa,pb)),inner)
    numeric=p.trans(numeric,p.prove(p.eq(numeric)[1],p.Z))
    condition=p.mismatch(p.L,p.R)
    body=p.negate_guard(numeric,raw_left,raw_right,p.cp(condition,p.R))
    context=p.quantifier_context(raw_left,raw_right,condition,body,universal=False)
    neg=lambda t:p.C(p.N,t)
    minus=lambda a,b:p.C(p.SUB,p.P(a,b))
    eq=lambda a,b:neg(p.mismatch(a,b))
    raw=p.C(p.ADD,p.P(p.L,p.R));predicate=neg(raw)
    total=p.SUM(p.Z,neg(predicate))
    ua,ub=neg(p.C(total,p.P(a,x))),neg(p.C(total,p.P(b,x)))
    bound=p.deep_align(bound,minus(eq(a,b),eq(ua,ub)),p.Z)
    h=neg(p.C(p.ADD,p.P(p.L,p.C(p.L,p.R))))
    k=neg(p.C(p.ADD,p.P(p.L,p.C(p.R,p.R))))
    va,vb=neg(neg(p.SUM(p.Z,h))),neg(neg(p.SUM(p.Z,k)))
    context=p.deep_align(context,minus(eq(p.C(p.L,p.R),p.C(p.R,p.R)),eq(va,vb)),p.Z)
    save(p,{'forall_bound_representatives':bound,'exists_parameter_representatives':context},
        'sum-bounded-quantifier-transport')

if __name__=='__main__':main()
