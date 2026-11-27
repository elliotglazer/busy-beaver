"""Arbitrary-index rules for an actual bounded formula and strict witness."""
import sys,json
from sum_arbitrary_index import ArbitraryIndex,save,HERE


def main():
    universal='--exists' not in sys.argv
    p=ArbitraryIndex();p.a.limit=700000;p.proof_limit=600000
    s,t,x=p.coords;raw=p.plus(p.L,p.R)
    if universal:
        bound_guard=p.import_facts(HERE/'sum-bounded-quantifier-transport.json.gz',
            ['forall_bound_representatives'])['forall_bound_representatives']
    else:
        common=p.import_facts(HERE/'sum-quotient-arithmetic.json.gz',
            ['equality_addition_common'])['equality_addition_common']
        numeric=p.liftSub(p.refl(p.eqfn(s,t)),common)
        numeric=p.trans(numeric,p.prove(p.eq(numeric)[1],p.Z))
        index_guard=p.negate_guard(numeric,p.plus(s,x),p.plus(t,x),p.mismatch(s,t))
        bound_guard=p.quantifier_bound(raw,index_guard,universal=False)
    rejected=False
    try:p.arbitrary_rule(raw,p.refl(p.Z),universal)
    except AssertionError:rejected=True
    assert rejected,'invalid quantifier bound guard accepted'
    result=p.arbitrary_rule(raw,bound_guard,universal)
    neg=lambda a:p.C(p.N,a)
    minus=lambda a,b:p.C(p.SUB,p.P(a,b))
    conjunction=lambda a,b:minus(a,neg(b))
    predicate=neg(p.C(p.ADD,p.P(p.L,p.R)))
    all_value=neg(p.SUM(p.Z,neg(predicate)))
    exists_value=neg(neg(p.SUM(p.Z,predicate)))
    q=p.C(all_value if universal else exists_value,p.P(t,x))
    witness=p.C(predicate,p.P(s,x));strict=neg(neg(minus(t,s)))
    target=minus(conjunction(strict,q),witness) if universal else minus(conjunction(strict,witness),q)
    result=p.deep_align(result,target,p.Z)
    label='arbitrary_forall_elimination' if universal else 'arbitrary_exists_introduction'
    facts={label:result}
    if not universal:
        # Witness 0 is strictly below3 and is not its last index2.
        three=p.cp(p.S,p.cp(p.S,p.one))
        assignment=p.pack3([p.Z,three,p.Z])
        instance=p.inst(result,assignment)
        _,_,exists=p.quantifiers(raw)
        value=p.cp(exists,p.P(three,p.Z))
        antecedent=p.aa(p.lt(p.Z,three),p.cp(p.nn(raw),p.P(p.Z,p.Z)))
        true=p.prove(antecedent,p.one)
        proof=p.boolean_guard_truth(instance,true,p.get_neg(value))
        literal=neg(neg(p.C(p.SUM(p.Z,predicate),p.P(p.C(p.S,p.C(p.S,p.one)),p.Z))))
        facts['nonboundary_existential_witness']=p.deep_align(proof,literal,p.one)
    prefix='sum-arbitrary-forall' if universal else 'sum-arbitrary-exists'
    save(p,facts,prefix,max_bytes=24000000)
    (HERE/(prefix+'-input-control.json')).write_text(json.dumps({
        'invalid_bound_guard_rejected':rejected,'source_predicate':'N(i+x)',
        'nonboundary_witness':None if universal else {'witness':0,'bound':3,'last_index':2}},indent=2)+'\n')

if __name__=='__main__':main()
