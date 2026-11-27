"""SUM bound congruence consumes a proved summand-index congruence."""
from sum_sum_quotient import Sums,save,HERE


class BoundSums(Sums):
    def minus(self,a,b):return self.cp(self.SUB,self.pp(a,b))
    def weak_zero_pair(self,f,gap,face0,face1,recurrence):
        """Zero faces and F(Sa,Sb)+gap=F(a,b) imply F=0, with a parameter."""
        row=self.cs(1,f)
        base=self.cs_axis_zero(1,f,0,face0)
        base=self.align(self.inst(base,self.B),self.C(row,self.B),self.Z)
        head=self.inst(self.head_cs(1,f),self.incs[0])
        zero_head=self.inst(face1,self.incs[0])
        commute=self.commute_cs(1,self.cp(f,self.incs[1]),self.incs[0])
        head=self.trans(head,self.plus_eq(zero_head,self.canonical_eq(commute)))
        both=self.pack3([self.cp(self.S,self.coords[0]),self.cp(self.S,self.coords[1]),self.coords[2]])
        fjoint=self.cp(f,both)
        head=self.trans(head,self.inst(self.zero_left,self.cs(1,fjoint)))
        linear=self.linear_cs(1,fjoint,gap)
        summed=self.lift_cs(1,self.canonical_eq(recurrence))
        relation=self.trans(self.sym(linear),summed)
        gap_sum=self.cs(1,gap)
        relation=self.trans(self.plus_eq(head,self.refl(gap_sum)),relation)
        expansion=self.inst(self.step_cs(1,f),self.incs[0])
        expanded=self.plus_eq(expansion,self.refl(gap_sum))
        expanded=self.trans(expanded,self.assoc_at(self.cp(row,self.incs[0]),self.cp(f,self.incs[0]),gap_sum))
        relation=self.trans(self.sym(expanded),relation)
        row_gap=self.plus(self.cp(f,self.incs[0]),gap_sum)
        result=self.decreasing_zero(row,row_gap,base,relation)
        return self.unsum(1,f,result)
    def monotone_failure(self,raws,guard,addition):
        """Closed Boolean side proofs yield next_failure+gap=old_failure."""
        p,q,r,s=[self.boolean(i) for i in range(4)]
        failure=self.minus(p,q);next_failure=self.minus(p,s)
        gap=self.minus(failure,next_failure)
        violation=self.plus(self.minus(p,r),self.aa(q,self.aa(r,self.nn(s))))
        mask=self.nn(violation)
        lhs=self.plus(next_failure,gap)
        template=self.truth_identity(self.aa(lhs,mask),self.aa(failure,mask),4)
        argument=self.Z
        for raw in reversed(raws):argument=self.P(raw,argument)
        middle=self.inst(template,argument)
        p,q,r,s=[self.nn(raw) for raw in raws]
        failure=self.minus(p,q);next_failure=self.minus(p,s)
        gap=self.minus(failure,next_failure);lhs=self.plus(next_failure,gap)
        violation_zero=self.plus_eq(guard,addition)
        violation_zero=self.trans(violation_zero,self.prove(self.eq(violation_zero)[1],self.Z))
        mask_one=self.liftN(violation_zero)
        mask_one=self.trans(mask_one,self.prove(self.eq(mask_one)[1],self.one))
        left=self.liftAnd(self.refl(lhs),mask_one)
        left=self.trans(left,self.prove(self.eq(left)[1],lhs))
        right=self.liftAnd(self.refl(failure),mask_one)
        right=self.trans(right,self.prove(self.eq(right)[1],failure))
        return gap,self.trans(self.sym(left),self.trans(middle,right))
    def bound_guard(self,initial,summand,index_guard):
        """Input: a closed proof E(a,b)-E(h(a,x),h(b,x))=0.
        Output: E(a,b)-E(SUM(f,h)(a,x),SUM(f,h)(b,x))=0.
        No pointwise assumption or new axiom is introduced.
        """
        a,b,x=self.coords
        ja,jb=self.pp(a,x),self.pp(b,x)
        h,k=self.cp(summand,ja),self.cp(summand,jb)
        index_guard=self.align(index_guard,self.minus(self.eqfn(a,b),self.eqfn(h,k)),self.Z)
        total=self.SUM(initial,summand)
        u,v=self.cp(total,ja),self.cp(total,jb)
        next_u,next_v=self.plus(u,h),self.plus(v,k)
        raws=[self.mismatch(a,b),self.mismatch(u,v),self.mismatch(h,k),self.mismatch(next_u,next_v)]
        addition=self.inst(self.addition_binary,self.P(u,self.P(v,self.P(h,k))))
        gap,recurrence=self.monotone_failure(raws,index_guard,addition)
        failure=self.minus(self.eqfn(a,b),self.eqfn(u,v))
        both=self.pack3([self.cp(self.S,a),self.cp(self.S,b),x])
        values=self.liftN(self.mismatch_cong(self.inst(self.ax(7,initial,summand),ja),
            self.inst(self.ax(7,initial,summand),jb)))
        inputs=self.prove(self.C(self.eqfn(a,b),both),self.eqfn(a,b))
        step=self.liftSub(inputs,values)
        step=self.align(step,self.C(failure,both),self.eq(step)[1])
        recurrence=self.trans(self.plus_eq(self.canonical_eq(step),self.refl(gap)),recurrence)
        faces=[]
        for i in range(2):
            face=self.finite_zero(self.cp(failure,self.zeros[i]),[1-i])
            faces.append(self.align(face,self.C(failure,self.zeros[i]),self.Z))
        return self.weak_zero_pair(failure,gap,faces[0],faces[1],recurrence)
    def guarded_context(self,f,g,h,k,condition_raw,initial_guard,summand_guard):
        """For e=N(condition_raw), consume e-E(f,g)=0 and
        e(parameter)-E(h,k)=0; produce e(parameter)-E(SUM(f,h),SUM(g,k))=0.
        Both premises are existing proof lines, never inserted assumptions.
        """
        e=self.nn(condition_raw);ep=self.cp(e,self.R)
        initial_guard=self.align(initial_guard,self.minus(e,self.eqfn(f,g)),self.Z)
        summand_guard=self.align(summand_guard,self.minus(ep,self.eqfn(h,k)),self.Z)
        left,right=self.SUM(f,h),self.SUM(g,k)
        failure=self.minus(ep,self.eqfn(left,right))
        base_values=self.liftN(self.mismatch_cong(self.ax(6,f,h),self.ax(6,g,k)))
        base=self.liftSub(self.refl(e),base_values)
        base=self.trans(base,initial_guard)
        base=self.align(base,self.C(failure,self.B),self.Z)
        next_left,next_right=self.plus(left,h),self.plus(right,k)
        raws=[self.cp(condition_raw,self.R),self.mismatch(left,right),
            self.mismatch(h,k),self.mismatch(next_left,next_right)]
        addition=self.inst(self.addition_binary,self.P(left,self.P(right,self.P(h,k))))
        gap,recurrence=self.monotone_failure(raws,summand_guard,addition)
        values=self.liftN(self.mismatch_cong(self.ax(7,f,h),self.ax(7,g,k)))
        condition=self.same(self.C(ep,self.T),ep)
        step=self.liftSub(condition,values)
        step=self.align(step,self.C(failure,self.T),self.eq(step)[1])
        recurrence=self.trans(self.plus_eq(self.canonical_eq(step),self.refl(gap)),recurrence)
        return self.decreasing_zero(failure,gap,base,recurrence)


def main():
    p=BoundSums();a,b,x=p.coords
    common=p.import_facts(HERE/'sum-quotient-arithmetic.json.gz',
        ['equality_addition_common'])['equality_addition_common']
    change=p.liftSub(p.refl(p.eqfn(a,b)),common)
    guard=p.trans(change,p.prove(p.eq(change)[1],p.Z))
    result=p.bound_guard(p.Z,p.ADD,guard)
    minus=lambda a,b:p.C(p.SUB,p.P(a,b))
    eq=lambda a,b:p.C(p.N,p.mismatch(a,b))
    total=p.SUM(p.Z,p.ADD)
    left=p.C(total,p.P(a,x));right=p.C(total,p.P(b,x))
    result=p.align(result,minus(eq(a,b),eq(left,right)),p.Z)
    facts={'sum_bound_guard':result}
    # A genuine parameter-context use: the summands n+a and n+b are related
    # under E(a,b), with no assumption that they are literally equal functions.
    pa,pb=p.cp(p.L,p.R),p.cp(p.R,p.R)
    h,k=p.plus(p.L,pa),p.plus(p.L,pb)
    turn=p.liftN(p.mismatch_cong(p.commute_at(p.L,pa),p.commute_at(p.L,pb)))
    inner=p.trans(turn,p.add_invariant(pa,pb,p.L))
    summand_guard=p.liftSub(p.refl(p.eqfn(pa,pb)),inner)
    summand_guard=p.trans(summand_guard,p.prove(p.eq(summand_guard)[1],p.Z))
    condition_raw=p.mismatch(p.L,p.R)
    initial_guard=p.prove(p.minus(p.nn(condition_raw),p.eqfn(p.Z,p.Z)),p.Z)
    context=p.guarded_context(p.Z,p.Z,h,k,condition_raw,initial_guard,summand_guard)
    hraw=p.C(p.ADD,p.P(p.L,p.C(p.L,p.R)))
    kraw=p.C(p.ADD,p.P(p.L,p.C(p.R,p.R)))
    target=minus(eq(p.C(p.L,p.R),p.C(p.R,p.R)),eq(p.SUM(p.Z,hraw),p.SUM(p.Z,kraw)))
    facts['sum_parameter_context_guard']=p.align(context,target,p.Z)
    save(p,facts,'sum-quotient-bound')

if __name__=='__main__':main()
