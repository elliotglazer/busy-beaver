"""Bounds for the uniform first-failure witness, using frozen20 only."""
import sys
from sum_witness_invariant import Witness
from sum_parameter import sum_congruence
from sum_quantifiers import save,HERE


class Bounds(Witness):
    def predecessor_bound(self,raw):
        pred=self.minus(self.I,self.one)
        positive=self.nn(self.nn(self.L))
        difference=self.minus(self.plus(self.L,self.R),self.cp(pred,self.L))
        f=self.minus(positive,self.nn(self.nn(difference)))
        base=self.prove(self.C(f,self.B),self.C(self.Z,self.B))
        # (S(c)+d)-c=S(d), using only actual additive laws and cancellation.
        left_successor=self.inst(self.left_succ,self.P(self.R,self.L))
        right_successor=self.inst(self.left_succ,self.P(self.L,self.R))
        turn=self.canonical_eq(self.right(self.S,self.commute_at(self.L,self.R)))
        add_equality=self.trans(left_successor,self.trans(turn,self.sym(right_successor)))
        cancel=self.import_facts(HERE/'sum-subtraction-fragments.json',
            ['subtraction_add_cancel'])['subtraction_add_cancel']
        shifted=self.liftSub(add_equality,self.refl(self.L))
        shifted=self.trans(shifted,self.inst(cancel,self.P(self.L,self.cp(self.S,self.R))))
        diff_step=self.trans(self.prove(self.C(difference,self.T),self.eq(shifted)[0]),shifted)
        lower=self.prove(self.C(positive,self.T),self.one)
        step=self.liftSub(lower,self.liftN(self.liftN(diff_step)))
        step=self.trans(step,self.prove(self.eq(step)[1],self.Z))
        step=self.deep_align(step,self.C(f,self.T),self.C(self.Z,self.T))
        generic=self.cases(f,self.Z,base,step)

        _,all_prefix,_=self.quantifiers(raw)
        next_all=self.cp(all_prefix,self.T)
        count=self.SUM(self.Z,next_all);complement=self.SUM(self.Z,self.nn(next_all))
        applied=self.inst(generic,self.P(count,complement))
        decomposition=self.import_facts(HERE/'sum-witness-decomposition.json.gz',
            ['count_complement_decomposition'],{'witness_predicate_body':raw})['count_complement_decomposition']
        decomposition=self.deep_align(decomposition,self.plus(count,complement),self.L)
        change=self.liftSub(self.refl(self.nn(self.nn(count))),self.liftN(self.liftN(
            self.liftSub(decomposition,self.refl(self.cp(pred,count))))))
        applied=self.deep_align(applied,self.eq(change)[0],self.Z)
        return self.trans(self.sym(change),applied)

    def positive_count(self,raw):
        predicate,all_prefix,_=self.quantifiers(raw)
        next_all=self.cp(all_prefix,self.T);count=self.SUM(self.Z,next_all)
        initial_raw=self.cp(raw,self.pp(self.Z,self.R));initial=self.nn(initial_raw)
        positive=self.nn(self.nn(self.L))
        mask=self.aa(initial,self.nn(predicate))
        f=self.minus(mask,positive)
        base=self.prove(self.C(f,self.B),self.C(self.Z,self.B))
        a,b=[self.boolean(i) for i in range(2)]
        bound=self.truth_identity(self.minus(self.aa(a,self.nn(b)),self.one),self.Z,2)
        bound=self.inst(bound,self.pack([initial_raw,self.cp(raw,self.T)]))
        step=self.trans(self.prove(self.C(f,self.T),self.eq(bound)[0]),bound)
        step=self.deep_align(step,self.C(f,self.T),self.C(self.Z,self.T))
        generic=self.cases(f,self.Z,base,step)
        generic=self.inst(generic,self.P(count,self.R))

        failed=self.import_facts(HERE/'sum-witness-failure-value.json.gz',
            ['count_failure_value'],{'witness_predicate_body':raw})['count_failure_value']
        failed=self.deep_align(failed,self.cp(predicate,self.pp(count,self.R)),next_all)
        recurrence=self.recursions(raw)['bounded_all_successor']
        failed=self.trans(failed,self.canonical_eq(recurrence))
        positive_count=self.nn(self.nn(count))
        changed=self.liftSub(self.liftAnd(self.refl(initial),self.liftN(failed)),self.refl(positive_count))
        generic=self.deep_align(generic,self.eq(changed)[0],self.Z)
        old_zero=self.trans(self.sym(changed),generic)

        p0,an,pn,pos=[self.boolean(i) for i in range(4)]
        old=self.minus(self.aa(p0,self.nn(self.aa(an,pn))),pos)
        goal=self.minus(self.aa(p0,self.nn(pn)),pos)
        consequence=self.truth_identity(self.aa(goal,self.nn(old)),self.Z,4)
        args=self.pack([initial_raw,self.get_neg(all_prefix),raw,self.nn(count)])
        consequence=self.inst(consequence,args)
        goal=self.minus(self.aa(initial,self.nn(predicate)),positive_count)
        collapsed=self.liftAnd(self.refl(goal),self.liftN(old_zero))
        collapsed=self.trans(collapsed,self.prove(self.eq(collapsed)[1],goal))
        return self.trans(self.sym(collapsed),consequence)

    def count_decomposition(self,raw):
        _,all_prefix,_=self.quantifiers(raw)
        next_all=self.cp(all_prefix,self.T)
        count=self.SUM(self.Z,next_all)
        complement=self.SUM(self.Z,self.nn(next_all))
        bit=self.boolean(0)
        split=self.truth_identity(self.plus(bit,self.nn(bit)),self.one,1)
        split=self.inst(split,self.pack([self.get_neg(next_all)]))
        total=self.sym(self.linear_sum(next_all,self.nn(next_all)))
        total=self.trans(total,sum_congruence(self,self.refl(self.Z),split))
        sum_one=self.SUM(self.Z,self.one)
        one_count=self.induct(sum_one,self.L,self.C(self.S,self.C(self.L,self.R)))
        return self.deep_align(self.trans(total,one_count),self.plus(count,complement),self.L)


def main():
    p=Bounds();raw=p.V('witness_predicate_body')
    if '--predecessor-bound' in sys.argv:
        result=p.predecessor_bound(raw)
        neg=lambda a:p.C(p.N,a)
        minus=lambda a,b:p.C(p.SUB,p.P(a,b))
        all_prefix=neg(p.SUM(p.Z,neg(neg(raw))))
        count=p.SUM(p.Z,p.C(all_prefix,p.T))
        pred=minus(p.I,p.one);w=p.C(pred,count)
        strict=neg(neg(minus(p.L,w)))
        result=p.deep_align(result,minus(neg(neg(count)),strict),p.Z)
        save(p,{'positive_count_predecessor_bound':result},'sum-witness-predecessor-bound')
        return
    if '--positive' in sys.argv:
        result=p.positive_count(raw)
        neg=lambda a:p.C(p.N,a)
        minus=lambda a,b:p.C(p.SUB,p.P(a,b))
        conjunction=lambda a,b:minus(a,neg(b))
        predicate=neg(raw);all_prefix=neg(p.SUM(p.Z,neg(predicate)))
        count=p.SUM(p.Z,p.C(all_prefix,p.T))
        initial=p.C(predicate,p.P(p.Z,p.R))
        goal=minus(conjunction(initial,neg(predicate)),neg(neg(count)))
        result=p.deep_align(result,goal,p.Z)
        save(p,{'failed_induction_count_positive':result},'sum-witness-positive')
        return
    result=p.count_decomposition(raw)
    neg=lambda a:p.C(p.N,a)
    all_prefix=neg(p.SUM(p.Z,neg(neg(raw))))
    next_all=p.C(all_prefix,p.T)
    count=p.SUM(p.Z,next_all);complement=p.SUM(p.Z,neg(next_all))
    endpoint=p.C(p.ADD,p.P(count,complement))
    result=p.deep_align(result,endpoint,p.L)
    save(p,{'count_complement_decomposition':result},'sum-witness-decomposition')

if __name__=='__main__':main()
