"""Order decomposition and extra-offset bounded quantifier rules."""
from sum_quantifiers import Quantifiers,save,HERE


class ArbitraryIndex(Quantifiers):
    def lt(self,a,b):return self.nn(self.nn(self.minus(b,a)))
    def order_witness(self):
        a,b,_=self.coords
        pred=self.minus(self.I,self.one)
        diff=self.minus(b,a)
        witness=self.plus(a,self.cp(self.S,self.cp(pred,diff)))
        failure=self.minus(self.lt(a,b),self.eqfn(b,witness))
        faces=[]
        for i in range(2):
            face=self.finite_zero(self.cp(failure,self.zeros[i]),[1-i])
            faces.append(self.align(face,self.C(failure,self.zeros[i]),self.Z))
        both=self.pack3([self.cp(self.S,a),self.cp(self.S,b),self.coords[2]])
        positive=self.prove(self.C(self.lt(a,b),both),self.lt(a,b))
        successor=self.inst(self.left_succ,self.P(self.cp(self.S,self.cp(pred,diff)),a))
        step=self.prove(self.C(witness,both),self.eq(successor)[0])
        step=self.trans(step,successor)
        equal=self.liftN(self.mismatch_cong(self.same(self.C(b,both),self.cp(self.S,b)),step))
        equal=self.trans(equal,self.prove(self.eq(equal)[1],self.eqfn(b,witness)))
        joint=self.align(self.liftSub(positive,equal),self.C(failure,both),failure)
        return self.zero_pair_parameter(failure,faces[0],faces[1],joint)
    def offset_decrease(self,raws,prefix,universal):
        current,next_value,witness=[self.boolean(i) for i in range(3)]
        old=self.minus(current,witness) if universal else self.minus(witness,current)
        new=self.minus(next_value,witness) if universal else self.minus(witness,next_value)
        violation=self.minus(next_value,current) if universal else self.minus(current,next_value)
        mask=self.nn(violation);gap=self.minus(old,new)
        lhs=self.plus(new,gap)
        template=self.truth_identity(self.aa(lhs,mask),self.aa(old,mask),3)
        argument=self.P(raws[0],self.P(raws[1],self.P(raws[2],self.Z)))
        middle=self.inst(template,argument)
        current,next_value,witness=[self.nn(raw) for raw in raws]
        old=self.minus(current,witness) if universal else self.minus(witness,current)
        new=self.minus(next_value,witness) if universal else self.minus(witness,next_value)
        gap=self.minus(old,new);lhs=self.plus(new,gap)
        mask_one=self.liftN(prefix)
        mask_one=self.trans(mask_one,self.prove(self.eq(mask_one)[1],self.one))
        left=self.liftAnd(self.refl(lhs),mask_one)
        left=self.trans(left,self.prove(self.eq(left)[1],lhs))
        right=self.liftAnd(self.refl(old),mask_one)
        right=self.trans(right,self.prove(self.eq(right)[1],old))
        return gap,self.trans(self.sym(left),self.trans(middle,right))
    def offset_rule(self,raw,universal=True):
        """U(s+S(d),x)->P(s,x), or P(s,x)->X(s+S(d),x)."""
        predicate,all_value,exists_value=self.quantifiers(raw)
        quantifier=all_value if universal else exists_value
        d,s,x=self.coords
        bound=self.plus(s,self.cp(self.S,d))
        current=self.cp(quantifier,self.pp(bound,x))
        witness=self.cp(predicate,self.pp(s,x))
        failure=self.minus(current,witness) if universal else self.minus(witness,current)
        recursions=self.recursions(raw)
        rules=self.recursive_rules(raw,recursions)
        label='forall_last_elimination' if universal else 'exists_last_introduction'
        boundary=rules[label]
        base=self.prove(self.C(failure,self.B),self.eq(boundary)[0])
        base=self.trans(base,boundary)
        prefix=self.inst(rules['forall_prefix_elimination' if universal else 'exists_prefix_introduction'],self.P(bound,x))
        next_value=self.cp(current,self.T)
        raw_current=self.get_neg(current);raw_next=self.get_neg(next_value);raw_witness=self.get_neg(witness)
        assert None not in (raw_current,raw_next,raw_witness)
        expected=self.minus(next_value,current) if universal else self.minus(current,next_value)
        prefix=self.trans(self.prove(expected,self.eq(prefix)[0]),prefix)
        gap,recurrence=self.offset_decrease([raw_current,raw_next,raw_witness],prefix,universal)
        recurrence=self.align(recurrence,self.plus(self.cp(failure,self.T),gap),failure)
        return self.decreasing_zero(failure,gap,base,recurrence)
    def boolean_bound_transfer(self,relation_guard,offset_guard,raws,universal):
        strict,current,extended,witness=[self.boolean(i) for i in range(4)]
        violation=self.plus(self.minus(strict,self.eqfn(current,extended)),
            self.minus(extended,witness) if universal else self.minus(witness,extended))
        failure=self.minus(self.aa(strict,current),witness) if universal else self.minus(self.aa(strict,witness),current)
        template=self.truth_identity(self.aa(failure,self.nn(violation)),self.Z,4)
        argument=self.Z
        for raw in reversed(raws):argument=self.P(raw,argument)
        instance=self.inst(template,argument)
        strict,current,extended,witness=[self.nn(raw) for raw in raws]
        failure=self.minus(self.aa(strict,current),witness) if universal else self.minus(self.aa(strict,witness),current)
        zero=self.plus_eq(relation_guard,offset_guard)
        zero=self.trans(zero,self.prove(self.eq(zero)[1],self.Z))
        one=self.liftN(zero)
        one=self.trans(one,self.prove(self.eq(one)[1],self.one))
        change=self.liftAnd(self.refl(failure),one)
        change=self.trans(change,self.prove(self.eq(change)[1],failure))
        return self.trans(self.sym(change),instance)
    def arbitrary_rule(self,raw,bound_guard,universal=True):
        """The bound guard is a checked proof, not a pointwise axiom."""
        predicate,all_value,exists_value=self.quantifiers(raw)
        quantifier=all_value if universal else exists_value
        s,t,x=self.coords
        qs,qt=self.cp(quantifier,self.pp(s,x)),self.cp(quantifier,self.pp(t,x))
        # Check the exact premise before undertaking any proof generation.
        bound_guard=self.deep_align(bound_guard,self.minus(self.eqfn(s,t),self.eqfn(qs,qt)),self.Z)
        old=self.import_facts(HERE/'sum-quantifier-offset.json.gz',
            ['strict_order_witness','forall_extra_offset' if universal else 'exists_extra_offset'],
            {'bounded_predicate_body':raw})
        pred=self.minus(self.I,self.one)
        d=self.cp(pred,self.minus(t,s));extended_bound=self.plus(s,self.cp(self.S,d))
        qe=self.cp(quantifier,self.pp(extended_bound,x));ps=self.cp(predicate,self.pp(s,x))
        order=self.deep_align(old['strict_order_witness'],self.minus(self.lt(s,t),self.eqfn(t,extended_bound)),self.Z)
        bounds=self.inst(bound_guard,self.pack3([t,extended_bound,x]))
        bounds=self.deep_align(bounds,self.minus(self.eqfn(t,extended_bound),self.eqfn(qt,qe)),self.Z)
        relation=self.guard_chain(order,bounds,self.nn(self.minus(t,s)),
            self.mismatch(t,extended_bound),self.mismatch(qt,qe))
        offset=self.inst(old['forall_extra_offset' if universal else 'exists_extra_offset'],self.pack3([d,s,x]))
        wanted=self.minus(qe,ps) if universal else self.minus(ps,qe)
        offset=self.deep_align(offset,wanted,self.Z)
        raws=[self.get_neg(self.lt(s,t)),self.get_neg(qt),self.get_neg(qe),self.get_neg(ps)]
        assert None not in raws
        return self.boolean_bound_transfer(relation,offset,raws,universal)
    def boolean_guard_truth(self,guard,antecedent_true,raw_result):
        q=self.nn(raw_result);antecedent=self.eq(antecedent_true)[0]
        antecedent_true=self.align(antecedent_true,antecedent,self.one)
        guard=self.deep_align(guard,self.minus(antecedent,q),self.Z)
        change=self.liftSub(antecedent_true,self.refl(q))
        change=self.trans(change,self.same(self.eq(change)[1],self.nn(q)))
        not_zero=self.trans(self.sym(change),guard)
        twice=self.liftN(not_zero)
        twice=self.trans(twice,self.prove(self.eq(twice)[1],self.one))
        return self.trans(self.sym(self.inst(self.boolean_n3,raw_result)),twice)


def main():
    p=ArbitraryIndex();raw=p.V('bounded_predicate_body')
    order=p.order_witness()
    all_offset=p.offset_rule(raw,True);exists_offset=p.offset_rule(raw,False)
    neg=lambda a:p.C(p.N,a)
    minus=lambda a,b:p.C(p.SUB,p.P(a,b))
    plus=lambda a,b:p.C(p.ADD,p.P(a,b))
    eq=lambda a,b:neg(p.mismatch(a,b))
    a,b,_=p.coords;pred=minus(p.I,p.one)
    target=minus(neg(neg(minus(b,a))),eq(b,plus(a,p.C(p.S,p.C(pred,minus(b,a))))))
    order=p.deep_align(order,target,p.Z)
    d,s,x=p.coords
    predicate=neg(raw)
    all_value=neg(p.SUM(p.Z,neg(predicate)))
    exists_value=neg(neg(p.SUM(p.Z,predicate)))
    bound=plus(s,p.C(p.S,d));at=p.P(bound,x);w=p.C(predicate,p.P(s,x))
    all_offset=p.deep_align(all_offset,minus(p.C(all_value,at),w),p.Z)
    exists_offset=p.deep_align(exists_offset,minus(w,p.C(exists_value,at)),p.Z)
    save(p,{'strict_order_witness':order,'forall_extra_offset':all_offset,
        'exists_extra_offset':exists_offset},'sum-quantifier-offset')

if __name__=='__main__':main()
