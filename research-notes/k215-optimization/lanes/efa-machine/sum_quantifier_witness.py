"""Bounded witnesses obtained from the already checked elementary downstep."""
import sys
from sum_downstep import Downstep
from sum_quantifiers import HERE,save


class Extraction(Downstep):
    def __init__(self):super().__init__(assembly=True)

    def failure_witness(self,raw):
        predicate,universal,_=self.quantifiers(raw)
        qraw=self.SUM(self.Z,self.nn(predicate))
        _,qq,_=self.quantifiers(qraw)
        count=self.SUM(self.Z,self.cp(qq,self.T))
        w=self.minus(count,self.one)
        at=self.pp(w,self.R);after=self.pp(self.cp(self.S,w),self.R)
        q_w=self.cp(universal,at);q_after=self.cp(universal,after)
        p_w=self.cp(predicate,at)
        lt_raw=self.nn(self.minus(self.L,w));strict=self.nn(lt_raw)
        inner_raw,inner_eq=self.canonical_conjunction(self.cp(qraw,at),q_after)
        middle_raw,middle_eq=self.canonical_conjunction(lt_raw,inner_raw)
        middle_eq=self.trans(middle_eq,self.liftAnd(self.refl(strict),inner_eq))
        final_raw,final_eq=self.canonical_conjunction(lt_raw,p_w)
        conclusion=self.aa(strict,self.aa(q_w,self.nn(q_after)))
        old=self.import_facts(HERE/'sum-downstep-full.json.gz',
            ['predecessor_full_clause'],{'witness_predicate_body':qraw})['predecessor_full_clause']
        start=self.aa(self.cp(universal,self.pp(self.Z,self.R)),self.nn(universal))
        old=self.deep_align(old,self.minus(start,conclusion),self.Z)
        start_eq=self.liftAnd(self.prove(self.cp(universal,self.pp(self.Z,self.R)),self.one),
            self.refl(self.nn(universal)))
        start_eq=self.trans(start_eq,self.prove(self.eq(start_eq)[1],self.nn(universal)))
        change=self.liftSub(start_eq,self.sym(middle_eq))
        first=self.trans(self.sym(change),old)
        first=self.deep_align(first,self.minus(self.nn(universal),self.nn(middle_raw)),self.Z)

        recurrence=self.inst(self.recursions(raw)['bounded_all_successor'],at)
        recurrence=self.deep_align(recurrence,q_after,self.aa(q_w,p_w))
        update=self.liftAnd(self.refl(strict),self.liftAnd(self.refl(q_w),self.liftN(recurrence)))
        a,b,c=[self.boolean(i) for i in range(3)]
        tautology=self.truth_identity(self.minus(self.aa(a,self.aa(b,self.nn(self.aa(b,c)))),
            self.aa(a,self.nn(c))),self.Z,3)
        tautology=self.inst(tautology,self.pack([lt_raw,self.cp(qraw,at),self.cp(raw,at)]))
        second=self.trans(self.liftSub(update,self.refl(self.aa(strict,self.nn(p_w)))),tautology)
        second=self.trans(self.liftSub(middle_eq,final_eq),second)
        second=self.deep_align(second,self.minus(self.nn(middle_raw),self.nn(final_raw)),self.Z)
        result=self.guard_chain(first,second,universal,middle_raw,final_raw)
        result=self.trans(self.liftSub(self.refl(self.nn(universal)),self.sym(final_eq)),result)
        return result,w

    def success_witness(self,raw):
        predicate,_,existential=self.quantifiers(raw)
        result=self.import_facts(HERE/'sum-quantifier-witness-forall.json.gz',
            ['bounded_universal_counterexample'],{'bounded_predicate_body':predicate})['bounded_universal_counterexample']
        anti=self.nn(predicate)
        _,universal,_=self.quantifiers(predicate)
        qraw=self.SUM(self.Z,self.nn(anti))
        _,qq,_=self.quantifiers(qraw)
        count=self.SUM(self.Z,self.cp(qq,self.T));w=self.minus(count,self.one)
        at=self.pp(w,self.R);strict=self.nn(self.nn(self.minus(self.L,w)))
        left=self.nn(universal);right=self.aa(strict,self.nn(self.cp(anti,at)))
        result=self.deep_align(result,self.minus(left,right),self.Z)
        dual=self.deep_align(self.duality(raw),left,existential)
        p_w=self.cp(predicate,at)
        value=self.inst(self.boolean_n3,self.cp(raw,at))
        value=self.deep_align(value,self.nn(self.cp(anti,at)),p_w)
        change=self.liftSub(dual,self.liftAnd(self.refl(strict),value))
        return self.trans(self.sym(change),result),w


def endpoint(p,raw,exists=False):
    n=lambda a:p.C(p.N,a)
    sub=lambda a,b:p.C(p.SUB,p.P(a,b))
    band=lambda a,b:sub(a,n(b))
    predicate=n(raw)
    test=n(predicate) if exists else predicate
    qraw=p.SUM(p.Z,n(test))
    prefix=n(qraw)
    prefix_prefix=n(p.SUM(p.Z,n(prefix)))
    count=p.SUM(p.Z,p.C(prefix_prefix,p.T))
    w=sub(count,p.one)
    strict=n(n(sub(p.L,w)))
    value=p.C(predicate,p.P(w,p.R))
    condition=n(n(p.SUM(p.Z,predicate))) if exists else n(prefix)
    return sub(condition,band(strict,value if exists else n(value)))


def main():
    exists='--exists' in sys.argv
    p=Extraction();raw=p.V('bounded_predicate_body')
    result,_=p.success_witness(raw) if exists else p.failure_witness(raw)
    result=p.deep_align(result,endpoint(p,raw,exists),p.Z)
    label='bounded_existential_witness' if exists else 'bounded_universal_counterexample'
    save(p,{label:result},'sum-quantifier-witness-'+('exists' if exists else 'forall'))


if __name__=='__main__':main()
