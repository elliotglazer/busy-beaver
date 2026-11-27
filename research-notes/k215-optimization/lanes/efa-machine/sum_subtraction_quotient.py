"""Two subtraction congruences from one frozen20 diagonal proof."""
from sum_quotient import Quotient,save,HERE


class Subtraction(Quotient):
    def minus(self,a,b):return self.cp(self.SUB,self.pp(a,b))
    def congruences(self):
        a,b,c=self.coords
        first=self.minus(self.eqfn(a,b),self.eqfn(self.minus(a,c),self.minus(b,c)))
        second=self.minus(self.eqfn(a,b),self.eqfn(self.minus(c,a),self.minus(c,b)))
        # One diagonal proof handles the sum of both nonnegative failures.
        failure=self.plus(first,second)
        faces=[]
        for i in range(3):
            indices=[1-i] if i<2 else []
            face=self.finite_zero(self.cp(failure,self.zeros[i]),indices)
            faces.append(self.align(face,self.C(failure,self.zeros[i]),self.Z))
        both=self.pack3([self.cp(self.S,x) for x in self.coords])
        joint=self.prove(self.C(failure,both),failure)
        combined=self.zero_triple(failure,faces,joint)
        # Additive cancellation extracts the separate zero equations.
        cancel=self.import_facts(HERE/'sum-subtraction-fragments.json',
            ['subtraction_add_cancel'])['subtraction_add_cancel']
        def extract(a,b,total):
            cancellation=self.inst(cancel,self.P(b,a))
            zero=self.liftSub(total,self.refl(b))
            zero=self.trans(zero,self.prove(self.eq(zero)[1],self.Z))
            return self.trans(self.sym(cancellation),zero)
        left=extract(first,second,combined)
        reverse=self.trans(self.commute_at(second,first),combined)
        right=extract(second,first,reverse)
        return left,right
    def transport(self,first,second,a,b,c,d,guard_first,guard_second):
        """Given E(a,b)=1 and E(c,d)=1, produce E(a-c,b-d)=1."""
        left_guard=self.inst(guard_first,self.pack3([a,b,c]))
        left=self.relation_from_guard(left_guard,first,self.minus(a,c),self.minus(b,c))
        right_guard=self.inst(guard_second,self.pack3([c,d,b]))
        right=self.relation_from_guard(right_guard,second,self.minus(b,c),self.minus(b,d))
        return self.relation_chain(left,right,self.minus(a,c),self.minus(b,c),self.minus(b,d))
    def consume_previous(self,guard_first,guard_second):
        self.relation_transitivity=self.import_facts(HERE/'sum-equality-transitivity.json.gz',
            ['equality_transitivity'])['equality_transitivity']
        a,b,c,d=self.L,self.cp(self.L,self.R),self.cp(self.L,self.cp(self.R,self.R)),self.cp(self.R,self.cp(self.R,self.R))
        pred=self.minus(self.I,self.one)
        u=self.minus(a,self.cp(self.S,b));v=self.cp(pred,self.minus(a,b))
        x=self.plus(c,self.minus(d,c));y=self.plus(d,self.minus(c,d))
        rec=self.import_facts(HERE/'sum-recursion-fragments.json',
            ['ordinary_recursion_zero_difference'])['ordinary_recursion_zero_difference']
        dec=self.import_facts(HERE/'sum-decomposition-fragments.json',
            ['max_decomposition_zero_difference'])['max_decomposition_zero_difference']
        first=self.relation_from_difference(self.inst(rec,self.P(a,b)),u,v)
        second=self.relation_from_difference(self.inst(dec,self.P(c,d)),x,y)
        return self.transport(first,second,u,v,x,y,guard_first,guard_second)


def main():
    p=Subtraction();first,second=p.congruences();a,b,c=p.coords
    minus=lambda x,y:p.C(p.SUB,p.P(x,y))
    eq=lambda x,y:p.C(p.N,p.mismatch(x,y))
    targets={'subtraction_first_argument':(minus(eq(a,b),eq(minus(a,c),minus(b,c))),p.Z),
        'subtraction_second_argument':(minus(eq(a,b),eq(minus(c,a),minus(c,b))),p.Z)}
    facts={'subtraction_first_argument':first,'subtraction_second_argument':second}
    facts['zero_diagonal_subtraction_transport']=p.consume_previous(first,second)
    a,b,c,d=p.L,p.C(p.L,p.R),p.C(p.L,p.C(p.R,p.R)),p.C(p.R,p.C(p.R,p.R))
    plus=lambda x,y:p.C(p.ADD,p.P(x,y))
    pred=minus(p.I,p.one)
    u=minus(a,p.C(p.S,b));v=p.C(pred,minus(a,b))
    x=plus(c,minus(d,c));y=plus(d,minus(c,d))
    targets['zero_diagonal_subtraction_transport']=(eq(minus(u,x),minus(v,y)),p.one)
    facts={k:p.align(v,*targets[k]) for k,v in facts.items()}
    save(p,facts,'sum-quotient-subtraction')

if __name__=='__main__':main()
