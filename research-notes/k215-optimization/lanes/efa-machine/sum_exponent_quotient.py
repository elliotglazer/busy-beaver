"""Quotient compatibility of the frozen primitive unary exponentiation."""
from sum_quotient import Quotient,save,HERE


class Exponent(Quotient):
    def __init__(self):
        super().__init__()
        self.common_add=self.import_facts(HERE/'sum-quotient-arithmetic.json.gz',
            ['equality_addition_common'])['equality_addition_common']
    def double(self,a):return self.plus(a,a)
    def double_successor(self):
        target=self.double(self.S)
        out=self.normalize(target)
        left=self.inst(self.left_succ,self.P(self.I,self.I))
        out=self.trans(out,self.canonical_eq(self.right(self.S,left)))
        return out
    def boolean_reflection(self,difference,raw_left,raw_right):
        """A proved zero difference implies literal equality for Boolean values."""
        a,b=self.nn(raw_left),self.nn(raw_right)
        mask=self.relation_from_difference(difference,a,b)
        x,y=self.boolean(0),self.boolean(1)
        indicator=self.eqfn(x,y)
        template=self.truth_identity(self.aa(indicator,x),self.aa(indicator,y),2)
        middle=self.inst(template,self.P(raw_left,self.P(raw_right,self.Z)))
        left=self.liftAnd(mask,self.refl(a))
        left=self.trans(left,self.prove(self.eq(left)[1],a))
        right=self.liftAnd(mask,self.refl(b))
        right=self.trans(right,self.prove(self.eq(right)[1],b))
        return self.trans(self.sym(left),self.trans(middle,right))
    def doubling_relation(self):
        a,b,_=self.coords
        x=self.eqfn(self.double(a),self.double(b));y=self.eqfn(a,b)
        failure=self.mismatch(x,y)
        faces=[]
        for i in range(2):
            face=self.finite_zero(self.cp(failure,self.zeros[i]),[1-i])
            faces.append(self.align(face,self.C(failure,self.zeros[i]),self.Z))
        ds=self.double_successor()
        px,py=self.inst(ds,a),self.inst(ds,b)
        step=self.liftN(self.mismatch_cong(px,py))
        two=self.cp(self.S,self.one)
        common=self.inst(self.common_add,self.pack3([self.double(a),self.double(b),two]))
        step=self.trans(step,self.prove(self.eq(step)[1],self.eq(common)[0]))
        step=self.trans(step,common)
        both=self.pack3([self.cp(self.S,a),self.cp(self.S,b),self.coords[2]])
        step=self.align(step,self.C(x,both),x)
        other=self.prove(self.C(y,both),y)
        joint=self.align(self.mismatch_cong(step,other),self.C(failure,both),failure)
        zero=self.zero_pair_parameter(failure,faces[0],faces[1],joint)
        return self.boolean_reflection(zero,self.mismatch(self.double(a),self.double(b)),self.mismatch(a,b))
    def exponent_guard(self,doubling):
        a,b,_=self.coords
        ea,eb=self.cp(self.EXP,a),self.cp(self.EXP,b)
        failure=self.cp(self.SUB,self.pp(self.eqfn(a,b),self.eqfn(ea,eb)))
        faces=[]
        for i in range(2):
            face=self.finite_zero(self.cp(failure,self.zeros[i]),[1-i])
            faces.append(self.align(face,self.C(failure,self.zeros[i]),self.Z))
        left=self.inst(self.ax(14),a);right=self.inst(self.ax(14),b)
        values=self.liftN(self.mismatch_cong(left,right))
        values=self.trans(values,self.inst(doubling,self.pack3([ea,eb,self.Z])))
        both=self.pack3([self.cp(self.S,a),self.cp(self.S,b),self.coords[2]])
        values=self.align(values,self.C(self.eqfn(ea,eb),both),self.eqfn(ea,eb))
        inputs=self.prove(self.C(self.eqfn(a,b),both),self.eqfn(a,b))
        joint=self.align(self.liftSub(inputs,values),self.C(failure,both),failure)
        return self.zero_pair_parameter(failure,faces[0],faces[1],joint)
    def consume_recursion(self,guard):
        a,b,_=self.coords
        pred=self.cp(self.SUB,self.pp(self.I,self.one))
        u=self.cp(self.SUB,self.pp(a,self.cp(self.S,b)))
        v=self.cp(pred,self.cp(self.SUB,self.pp(a,b)))
        rec=self.import_facts(HERE/'sum-recursion-fragments.json',
            ['ordinary_recursion_zero_difference'])['ordinary_recursion_zero_difference']
        related=self.relation_from_difference(self.inst(rec,self.P(a,b)),u,v)
        instance=self.inst(guard,self.pack3([u,v,self.Z]))
        return self.relation_from_guard(instance,related,self.cp(self.EXP,u),self.cp(self.EXP,v))


def main():
    p=Exponent();doubling=p.doubling_relation();guard=p.exponent_guard(doubling)
    transported=p.consume_recursion(guard)
    a,b,_=p.coords
    minus=lambda x,y:p.C(p.SUB,p.P(x,y))
    add=lambda x,y:p.C(p.ADD,p.P(x,y))
    eq=lambda x,y:p.C(p.N,p.mismatch(x,y))
    exp=lambda x:p.C(p.EXP,x)
    pred=minus(p.I,p.one);u=minus(a,p.C(p.S,b));v=p.C(pred,minus(a,b))
    targets={'equality_doubling_exact':(eq(add(a,a),add(b,b)),eq(a,b)),
        'exponent_guard':(minus(eq(a,b),eq(exp(a),exp(b))),p.Z),
        'zero_diagonal_exponent_transport':(eq(exp(u),exp(v)),p.one)}
    facts={'equality_doubling_exact':doubling,'exponent_guard':guard,
        'zero_diagonal_exponent_transport':transported}
    facts={k:p.align(v,*targets[k]) for k,v in facts.items()}
    save(p,facts,'sum-quotient-exponent')

if __name__=='__main__':main()
