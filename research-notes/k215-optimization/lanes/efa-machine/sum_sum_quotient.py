"""Proof-producing SUM quotient interfaces with explicit checked premises."""
from sum_quotient import Quotient,save,HERE
from sum_parameter import sum_congruence


class Sums(Quotient):
    def __init__(self):
        super().__init__()
        self.addition_binary=self.import_facts(HERE/'sum-quotient-arithmetic.json.gz',
            ['equality_addition_binary'])['equality_addition_binary']
    def boolean_induction(self,raw,base,step):
        """Consume proofs p(0,x)=1 and Imp(p,p next)=1 for p=N(raw)."""
        pred=self.nn(raw)
        self.align(base,self.C(pred,self.B),self.one)
        self.align(step,self.ii(pred,self.cp(pred,self.T)),self.one)
        theorem=self.import_facts(HERE/'sum-internal-induction.json',
            ['internal_bounded_induction'],{'predicate_body':raw})['internal_bounded_induction']
        theorem=self.canonical_eq(theorem)
        initial=self.nn(self.cp(pred,self.B))
        badstep=self.nn(self.ii(pred,self.cp(pred,self.T)))
        initial_zero=self.liftN(base)
        initial_zero=self.trans(initial_zero,self.prove(self.eq(initial_zero)[1],self.Z))
        step_zero=self.liftN(step)
        step_zero=self.trans(step_zero,self.prove(self.eq(step_zero)[1],self.Z))
        history_zero=sum_congruence(self,self.align(initial_zero,initial,self.Z),
            self.align(step_zero,badstep,self.Z))
        history_zero=self.trans(history_zero,self.zero_sum(self.Z))
        history_zero=self.trans(history_zero,self.prove(self.eq(history_zero)[1],self.Z))
        # Specialization can leave compositions inside SUM's two arguments.
        # Reduce these by proved SUM congruence, not by treating them as syntax.
        outer=self.get_neg(self.eq(theorem)[0])
        condition,body=self.a.nodes[self.a.nodes[outer][2]][1:]
        history=self.get_neg(condition)
        op,old_initial,old_step=self.a.nodes[history];assert op=='SUM'
        normalize_history=sum_congruence(self,self.same(old_initial,initial),self.same(old_step,badstep))
        history_zero=self.trans(normalize_history,history_zero)
        condition_one=self.liftN(history_zero)
        condition_one=self.trans(condition_one,self.prove(self.eq(condition_one)[1],self.one))
        simplify=self.liftN(self.liftSub(condition_one,self.refl(pred)))
        simplify=self.trans(simplify,self.prove(self.eq(simplify)[1],pred))
        return self.trans(self.sym(simplify),theorem)
    def pointwise(self,f,g,h,k,initial_proof,summand_proof):
        """E(f,g)=1 and E(h,k)=1, as supplied AX/MP proofs, imply equal SUMs."""
        initial_proof=self.align(initial_proof,self.eqfn(f,g),self.one)
        summand_proof=self.align(summand_proof,self.eqfn(h,k),self.one)
        left,right=self.SUM(f,h),self.SUM(g,k)
        pred=self.eqfn(left,right)
        base=self.liftN(self.mismatch_cong(self.ax(6,f,h),self.ax(6,g,k)))
        base=self.trans(base,initial_proof)
        base=self.align(base,self.C(pred,self.B),self.one)
        x,y=self.plus(left,h),self.plus(right,k)
        nextrel=self.eqfn(x,y)
        add=self.inst(self.addition_binary,self.P(left,self.P(right,self.P(h,k))))
        change=self.liftAnd(self.refl(pred),self.liftAnd(summand_proof,self.refl(self.nn(nextrel))))
        raw_guard=self.cp(self.SUB,self.pp(pred,nextrel))
        change=self.trans(change,self.prove(self.eq(change)[1],raw_guard))
        zero=self.trans(self.sym(change),add)
        nextstep=self.liftN(self.mismatch_cong(self.ax(7,f,h),self.ax(7,g,k)))
        nextstep=self.align(nextstep,self.C(pred,self.T),nextrel)
        change=self.liftSub(self.refl(pred),nextstep)
        zero=self.trans(change,zero)
        step=self.liftN(zero)
        step=self.trans(step,self.prove(self.eq(step)[1],self.one))
        return self.boolean_induction(self.mismatch(left,right),base,step)


def main():
    p=Sums();a,b=p.L,p.R
    minus=lambda x,y:p.C(p.SUB,p.P(x,y))
    pred=minus(p.I,p.one)
    h=minus(a,p.C(p.S,b));k=p.C(pred,minus(a,b))
    rec=p.import_facts(HERE/'sum-recursion-fragments.json',
        ['ordinary_recursion_zero_difference'])['ordinary_recursion_zero_difference']
    related=p.relation_from_difference(rec,h,k)
    initial=p.prove(p.eqfn(p.Z,p.Z),p.one)
    result=p.pointwise(p.Z,p.Z,h,k,initial,related)
    target=p.C(p.N,p.mismatch(p.SUM(p.Z,h),p.SUM(p.Z,k)))
    result=p.align(result,target,p.one)
    save(p,{'sum_quotient_context':result},'sum-quotient-context')

if __name__=='__main__':main()
