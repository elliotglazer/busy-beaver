"""Literal bounded-induction axiom consumers for the standard EFA target."""
from sum_quantifiers import Quantifiers,save,HERE


class Induction(Quantifiers):
    def split_initial(self,f,h):
        left=self.SUM(f,h);tail=self.SUM(self.Z,h)
        right=self.plus(self.cp(f,self.R),tail)
        lb=self.canonical_eq(self.ax(6,f,h))
        rb=self.plus_eq(self.refl(f),self.canonical_eq(self.ax(6,self.Z,h)))
        rb=self.trans(rb,self.prove(self.eq(rb)[1],f))
        base=self.align(self.trans(lb,self.sym(rb)),self.C(left,self.B),self.C(right,self.B))
        erase=self.pp(self.L,self.cp(self.R,self.R));previous=self.cp(self.L,self.R)
        witness=self.plus(previous,self.cp(h,erase))
        first=self.align(self.ax(7,f,h),self.C(left,self.T),self.C(witness,self.D(left)))
        rs=self.plus_eq(self.refl(self.cp(f,self.R)),self.canonical_eq(self.ax(7,self.Z,h)))
        rs=self.trans(rs,self.sym(self.assoc_at(self.cp(f,self.R),tail,h)))
        second=self.align(self.sym(rs),self.C(witness,self.D(right)),self.C(right,self.T))
        return self.mp(self.mp(self.mp(self.ax(19,left,right,witness),base),first),second)
    def bounded_axiom(self,raw):
        """Prove (P(0,x) and forall i<n(Pi -> P(Si))) -> P(n,x)."""
        predicate=self.nn(raw);initial=self.nn(self.cp(predicate,self.B))
        implication=self.ii(predicate,self.cp(predicate,self.T))
        bad=self.nn(implication);history=self.SUM(initial,bad)
        old=self.import_facts(HERE/'sum-internal-induction.json',
            ['internal_bounded_induction'],{'predicate_body':raw})['internal_bounded_induction']
        old=self.deep_align(old,self.ii(self.nn(history),predicate),self.one)
        split=self.split_initial(initial,bad)
        condition=self.liftN(split)
        tail=self.SUM(self.Z,bad)
        condition=self.trans(condition,self.inst(self.nadd,self.P(self.cp(initial,self.R),tail)))
        stable=self.inst(self.boolean_n3,self.cp(self.cp(raw,self.B),self.R))
        condition=self.trans(condition,self.liftAnd(stable,self.refl(self.nn(tail))))
        change=self.liftN(self.liftSub(condition,self.refl(predicate)))
        return self.trans(self.sym(change),old)
    def explicit_failure_instance(self):
        # P(n,a)=(n<=a), with downstep witness a whenever P(n,a) fails.
        raw=self.minus(self.L,self.R);predicate=self.nn(raw)
        at=self.P(self.R,self.R);next_at=self.P(self.cp(self.S,self.R),self.R)
        base=self.prove(self.cp(predicate,self.B),self.one)
        here=self.prove(self.cp(predicate,at),self.one)
        f=self.minus(self.cp(self.S,self.L),self.L)
        next_difference=self.induct(f,self.one,self.C(self.L,self.R))
        next_difference=self.inst(next_difference,self.P(self.R,self.Z))
        next_false=self.liftN(next_difference)
        next_false=self.trans(next_false,self.prove(self.eq(next_false)[1],self.Z))
        next_false=self.align(next_false,self.cp(predicate,next_at),self.Z)
        down=self.liftAnd(here,self.liftN(next_false))
        down=self.trans(down,self.prove(self.eq(down)[1],self.one))
        initial=self.inst(base,self.R)
        before=self.liftAnd(initial,self.refl(self.nn(predicate)))
        before=self.trans(before,self.prove(self.eq(before)[1],self.lt(self.R,self.L)))
        after=self.liftAnd(self.refl(self.lt(self.R,self.L)),down)
        after=self.trans(after,self.prove(self.eq(after)[1],self.lt(self.R,self.L)))
        change=self.liftN(self.liftSub(before,after))
        return self.trans(change,self.prove(self.eq(change)[1],self.one))
    def lt(self,a,b):return self.nn(self.nn(self.minus(b,a)))


def main():
    p=Induction();raw=p.V('induction_predicate_body')
    generic=p.bounded_axiom(raw)
    # A real quantified source instance phi(n,a)=forall j<n, j<a.
    below=p.lt(p.L,p.R)
    quantified_raw=p.SUM(p.Z,p.nn(below))
    quantified=p.bounded_axiom(quantified_raw)
    witness=p.explicit_failure_instance()
    neg=lambda a:p.C(p.N,a)
    minus=lambda a,b:p.C(p.SUB,p.P(a,b))
    conjunction=lambda a,b:minus(a,neg(b))
    implication=lambda a,b:neg(minus(a,b))
    def induction_formula(body):
        pred=neg(body);initial=p.C(p.C(pred,p.B),p.R)
        step=implication(pred,p.C(pred,p.T))
        every=neg(p.SUM(p.Z,neg(step)))
        return implication(conjunction(initial,every),pred)
    below_raw=neg(neg(minus(p.R,p.L)))
    quantified_literal=p.SUM(p.Z,neg(below_raw))
    generic=p.deep_align(generic,induction_formula(raw),p.one)
    quantified=p.deep_align(quantified,induction_formula(quantified_literal),p.one)
    pred=neg(minus(p.L,p.R))
    p0=p.C(p.C(pred,p.B),p.R)
    down=conjunction(p.C(pred,p.P(p.R,p.R)),neg(p.C(pred,p.P(p.C(p.S,p.R),p.R))))
    strict=neg(neg(minus(p.L,p.R)))
    failure_formula=implication(conjunction(p0,neg(pred)),conjunction(strict,down))
    witness=p.deep_align(witness,failure_formula,p.one)
    save(p,{'universal_bounded_induction_axiom':generic,
        'quantified_induction_instance':quantified,'elementary_failure_witness_instance':witness},
        'sum-induction-calibration')

if __name__=='__main__':main()
