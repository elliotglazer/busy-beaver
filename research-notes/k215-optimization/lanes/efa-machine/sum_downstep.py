"""Uniform elementary downstep witness; every step expands to frozen20 AX/MP."""
import sys
from sum_witness_bounds import Bounds
from sum_quantifiers import save,HERE
from sum_equivalence import Equality


class Downstep(Bounds):
    def __init__(self,assembly=False):
        if not assembly:
            super().__init__();return
        # Assembly needs Boolean arithmetic and literal composition, not the
        # large unused quotient-ADD/SUM compatibility dependencies.
        Equality.__init__(self)
        self.mul=self.SUM(self.Z,self.R);self.deep_cache={}
        self.import_facts(HERE/'sum-internal-induction.json',['internal_bounded_induction'])
        self.nadd=self.memo[self.E(self.nn(self.plus(self.L,self.R)),self.aa(self.nn(self.L),self.nn(self.R)))]
    def canonical_conjunction(self,raw_a,raw_b):
        a,b=self.nn(raw_a),self.nn(raw_b)
        raw=self.plus(self.nn(a),self.nn(b))
        equation=self.inst(self.nadd,self.P(self.nn(a),self.nn(b)))
        equation=self.trans(equation,self.liftAnd(self.inst(self.boolean_n3,raw_a),
            self.inst(self.boolean_n3,raw_b)))
        return raw,equation

    def conjunction_intro(self,first,second,raw_a,raw_b,raw_c):
        a,b,c=[self.boolean(i) for i in range(3)]
        old=self.plus(self.minus(a,b),self.minus(a,c))
        goal=self.minus(a,self.aa(b,c))
        law=self.truth_identity(self.aa(goal,self.nn(old)),self.Z,3)
        law=self.inst(law,self.pack([raw_a,raw_b,raw_c]))
        a,b,c=[self.nn(x) for x in (raw_a,raw_b,raw_c)]
        first=self.deep_align(first,self.minus(a,b),self.Z)
        second=self.deep_align(second,self.minus(a,c),self.Z)
        total=self.plus_eq(first,second)
        total=self.trans(total,self.prove(self.eq(total)[1],self.Z))
        collapse=self.liftAnd(self.refl(self.minus(a,self.aa(b,c))),self.liftN(total))
        collapse=self.trans(collapse,self.prove(self.eq(collapse)[1],self.minus(a,self.aa(b,c))))
        return self.trans(self.sym(collapse),law)

    def complete_downstep(self,raw):
        predicate,all_prefix,_=self.quantifiers(raw)
        next_all=self.cp(all_prefix,self.T);count=self.SUM(self.Z,next_all)
        pred=self.minus(self.I,self.one);w=self.cp(pred,count)
        initial_raw=self.cp(raw,self.pp(self.Z,self.R));initial=self.nn(initial_raw)
        fail_raw,fail_eq=self.canonical_conjunction(initial_raw,predicate)
        fail=self.nn(fail_raw)
        positive_raw=self.nn(count);positive=self.nn(positive_raw)
        lt_raw=self.nn(self.minus(self.L,w));strict=self.nn(lt_raw)
        at_w_raw=self.cp(raw,self.pp(w,self.R));at_w=self.nn(at_w_raw)
        after_raw=self.cp(raw,self.pp(self.cp(self.S,w),self.R));after=self.nn(after_raw)
        at_c_raw=self.cp(raw,self.pp(count,self.R));at_c=self.nn(at_c_raw)

        pos=self.import_facts(HERE/'sum-witness-positive.json.gz',
            ['failed_induction_count_positive'],{'witness_predicate_body':raw})['failed_induction_count_positive']
        pos=self.deep_align(pos,self.minus(self.aa(initial,self.nn(predicate)),positive),self.Z)
        pos=self.trans(self.liftSub(fail_eq,self.refl(positive)),pos)
        bound=self.import_facts(HERE/'sum-witness-predecessor-bound.json.gz',
            ['positive_count_predecessor_bound'],{'witness_predicate_body':raw})['positive_count_predecessor_bound']
        bound=self.deep_align(bound,self.minus(positive,strict),self.Z)
        lower=self.guard_chain(pos,bound,fail_raw,positive_raw,lt_raw)
        true_clause=self.import_facts(HERE/'sum-downstep-true.json.gz',
            ['predecessor_true_clause'],{'witness_predicate_body':raw})['predecessor_true_clause']
        true_clause=self.deep_align(true_clause,self.minus(positive,at_w),self.Z)
        truth=self.guard_chain(pos,true_clause,fail_raw,positive_raw,at_w_raw)

        # A failed P(n) forces failure at C by the exact checked value equation.
        value=self.import_facts(HERE/'sum-witness-failure-value.json.gz',
            ['count_failure_value'],{'witness_predicate_body':raw})['count_failure_value']
        value=self.deep_align(value,at_c,next_all)
        value=self.trans(value,self.canonical_eq(self.recursions(raw)['bounded_all_successor']))
        a,b,c=[self.boolean(i) for i in range(3)]
        failure_law=self.truth_identity(self.minus(self.aa(a,self.nn(c)),self.nn(self.aa(b,c))),self.Z,3)
        failure_law=self.inst(failure_law,self.pack([initial_raw,self.get_neg(all_prefix),raw]))
        false_c=self.trans(self.liftSub(fail_eq,self.liftN(value)),failure_law)
        guard_raw,guard_eq=self.canonical_conjunction(positive_raw,at_c)
        guard=self.conjunction_intro(pos,false_c,fail_raw,positive_raw,at_c)
        guard=self.trans(self.liftSub(self.refl(fail),guard_eq),guard)
        false_clause=self.import_facts(HERE/'sum-downstep-false.json.gz',
            ['predecessor_false_clause'],{'witness_predicate_body':raw})['predecessor_false_clause']
        false_clause=self.deep_align(false_clause,self.minus(self.aa(positive,self.nn(at_c)),self.nn(after)),self.Z)
        false_clause=self.trans(self.liftSub(guard_eq,self.refl(self.nn(after))),false_clause)
        falsity=self.guard_chain(guard,false_clause,fail_raw,guard_raw,after)

        inner_raw,inner_eq=self.canonical_conjunction(at_w_raw,after)
        inner=self.conjunction_intro(truth,falsity,fail_raw,at_w_raw,after)
        inner=self.trans(self.liftSub(self.refl(fail),inner_eq),inner)
        result=self.conjunction_intro(lower,inner,fail_raw,lt_raw,inner_raw)
        change=self.liftSub(fail_eq,self.liftAnd(self.refl(strict),inner_eq))
        return self.trans(self.sym(change),result)

    def predecessor_true(self,raw):
        predicate,all_prefix,_=self.quantifiers(raw)
        next_all=self.cp(all_prefix,self.T);count=self.SUM(self.Z,next_all)
        pred=self.minus(self.I,self.one)
        positive=self.nn(self.nn(self.L))
        at_pred=self.cp(predicate,self.pp(self.cp(pred,self.L),self.R))
        f=self.minus(self.aa(positive,all_prefix),at_pred)
        base=self.prove(self.C(f,self.B),self.C(self.Z,self.B))
        recurrence=self.recursions(raw)['bounded_all_successor']
        changed=self.liftSub(self.liftAnd(self.prove(self.C(positive,self.T),self.one),recurrence),
            self.prove(self.C(at_pred,self.T),predicate))
        a,b=[self.boolean(i) for i in range(2)]
        last=self.truth_identity(self.minus(self.aa(self.one,self.aa(a,b)),b),self.Z,2)
        last=self.inst(last,self.pack([self.get_neg(all_prefix),raw]))
        step=self.trans(changed,last)
        step=self.deep_align(step,self.C(f,self.T),self.C(self.Z,self.T))
        generic=self.cases(f,self.Z,base,step)
        generic=self.inst(generic,self.P(count,self.R))
        true_prefix=self.import_facts(HERE/'sum-witness-count-prefix.json.gz',
            ['count_is_true_prefix'],{'witness_predicate_body':raw})['count_is_true_prefix']
        positive_count=self.nn(self.nn(count))
        value=self.cp(predicate,self.pp(self.cp(pred,count),self.R))
        changed=self.liftSub(self.liftAnd(self.refl(positive_count),true_prefix),self.refl(value))
        changed=self.trans(changed,self.prove(self.eq(changed)[1],self.minus(positive_count,value)))
        generic=self.deep_align(generic,self.eq(changed)[0],self.Z)
        return self.trans(self.sym(changed),generic)

    def predecessor_false(self,raw):
        predicate,all_prefix,_=self.quantifiers(raw)
        next_all=self.cp(all_prefix,self.T);count=self.SUM(self.Z,next_all)
        pred=self.minus(self.I,self.one)
        positive=self.nn(self.nn(self.L))
        after=self.cp(predicate,self.pp(self.cp(self.S,self.cp(pred,self.L)),self.R))
        f=self.minus(self.aa(positive,self.nn(predicate)),self.nn(after))
        base=self.prove(self.C(f,self.B),self.C(self.Z,self.B))
        step=self.prove(self.C(f,self.T),self.C(self.Z,self.T))
        generic=self.cases(f,self.Z,base,step)
        return self.inst(generic,self.P(count,self.R))


def endpoint(p,raw,which):
    neg=lambda a:p.C(p.N,a)
    minus=lambda a,b:p.C(p.SUB,p.P(a,b))
    conjunction=lambda a,b:minus(a,neg(b))
    predicate=neg(raw);all_prefix=neg(p.SUM(p.Z,neg(predicate)))
    count=p.SUM(p.Z,p.C(all_prefix,p.T))
    pred=minus(p.I,p.one);w=p.C(pred,count)
    at=lambda t:p.C(predicate,p.P(t,p.R))
    positive=neg(neg(count))
    if which=='true':return minus(positive,at(w))
    if which=='full':
        failure=conjunction(at(p.Z),neg(predicate))
        strict=neg(neg(minus(p.L,w)))
        conclusion=conjunction(strict,conjunction(at(w),neg(at(p.C(p.S,w)))))
        return minus(failure,conclusion)
    return minus(conjunction(positive,neg(at(count))),neg(at(p.C(p.S,w))))


def main():
    which='full' if '--full' in sys.argv else 'false' if '--false' in sys.argv else 'true'
    p=Downstep(assembly=which=='full');raw=p.V('witness_predicate_body')
    result=p.complete_downstep(raw) if which=='full' else p.predecessor_false(raw) if which=='false' else p.predecessor_true(raw)
    result=p.deep_align(result,endpoint(p,raw,which),p.Z)
    save(p,{'predecessor_'+which+'_clause':result},'sum-downstep-'+which)

if __name__=='__main__':main()
