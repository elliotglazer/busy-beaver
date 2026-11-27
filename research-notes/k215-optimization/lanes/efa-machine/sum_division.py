"""Arithmetic lemmas for the bounded-sum division/power reconstruction."""
import sys
from sum_downstep import Downstep
from sum_parameter import sum_congruence
from sum_quantifiers import save,HERE


class Division(Downstep):
    def __init__(self):super().__init__(assembly=True)

    def division_terms(self):
        raw,predicate=self.quotient_predicate()
        _,all_prefix,_=self.quantifiers(raw)
        count=self.SUM(self.Z,self.cp(all_prefix,self.T))
        total=self.SUM(self.Z,predicate)
        division=self.cp(total,self.pp(self.L,self.I))
        return raw,predicate,all_prefix,count,total,division

    def division_count_equation(self):
        raw,predicate,all_prefix,count,total,division=self.division_terms()
        prefix=self.import_facts(HERE/'sum-division-prefix.json.gz',
            ['quotient_predicate_prefix'])['quotient_predicate_prefix']
        prefix=self.deep_align(prefix,self.cp(all_prefix,self.T),predicate)
        return sum_congruence(self,self.refl(self.Z),prefix)

    def largest_prefix_equation(self):
        raw,predicate,all_prefix,count,total,division=self.division_terms()
        x,y=self.cp(self.L,self.R),self.cp(self.R,self.R)
        largest=self.nn(self.minus(self.product(self.L,y),x))
        recursion=self.recursions(raw)
        base=self.trans(recursion['bounded_all_zero'],self.sym(self.prove(self.C(largest,self.B),self.one)))
        prefix=self.import_facts(HERE/'sum-division-prefix.json.gz',
            ['quotient_predicate_prefix'])['quotient_predicate_prefix']
        prefix=self.deep_align(prefix,self.C(all_prefix,self.T),self.C(largest,self.T))
        return self.cases(all_prefix,largest,base,prefix)

    def division_unit(self):
        raw,predicate,all_prefix,count,total,division=self.division_terms()
        assignment=self.P(self.I,self.P(self.I,self.one))
        largest=self.inst(self.largest_prefix_equation(),assignment)
        unit_product=self.induct(self.product(self.L,self.one),self.L,self.C(self.S,self.C(self.L,self.R)))
        unit_product=self.inst(unit_product,self.P(self.I,self.Z))
        at_one=self.liftN(self.liftSub(unit_product,self.refl(self.I)))
        at_one=self.trans(at_one,self.prove(self.eq(at_one)[1],self.one))
        true_prefix=self.trans(largest,at_one)
        selected=self.import_facts(HERE/'sum-witness-selection.json.gz',
            ['literal_count_selection'],{'witness_predicate_body':raw})['literal_count_selection']
        selected=self.inst(selected,assignment)
        count_eq=self.inst(self.division_count_equation(),assignment)
        change=self.select_cong(true_prefix,count_eq,self.refl(self.I))
        unit=self.cp(division,self.pp(self.I,self.one))
        change=self.trans(change,self.prove(self.eq(change)[1],unit))
        selected=self.deep_align(selected,self.eq(change)[0],self.I)
        return self.trans(self.sym(change),selected)

    def division_lower(self):
        raw,predicate,all_prefix,count,total,division=self.division_terms()
        largest_eq=self.largest_prefix_equation()
        true_count=self.import_facts(HERE/'sum-witness-count-prefix.json.gz',
            ['count_is_true_prefix'],{'witness_predicate_body':raw})['count_is_true_prefix']
        true_count=self.deep_align(true_count,self.cp(all_prefix,self.pp(count,self.R)),self.one)
        change=self.canonical_eq(self.right(all_prefix,self.pair_cong(self.division_count_equation(),self.refl(self.R))))
        true_total=self.trans(self.sym(change),true_count)
        largest_total=self.inst(largest_eq,self.P(total,self.R))
        true_total=self.trans(self.sym(largest_total),true_total)
        result=self.inst(true_total,self.P(self.L,self.I))
        return self.deep_align(result,self.nn(self.minus(self.product(division,self.R),self.L)),self.one)

    def positive_multiplier_exceeds(self):
        """NN(y) implies (x+1)*y>x; cases on y, with parameter x."""
        y,x=self.L,self.R
        positive=self.nn(self.nn(y))
        diff=self.minus(self.product(self.cp(self.S,x),y),x)
        f=self.minus(positive,self.nn(self.nn(diff)))
        base=self.prove(self.C(f,self.B),self.C(self.Z,self.B))
        commute=self.import_facts(HERE/'sum-quotient-arithmetic.json.gz',
            ['multiplication_commutative'])['multiplication_commutative']
        sx=self.cp(self.S,x)
        swapped=self.inst(commute,self.P(sx,self.cp(self.S,y)))
        stepped=self.inst(self.ax(7,self.Z,self.R),self.P(y,sx))
        changed=self.plus_eq(self.inst(commute,self.P(y,sx)),self.refl(sx))
        product_step=self.trans(swapped,self.trans(stepped,changed))
        old_product=self.product(sx,y)
        left_succ=self.inst(self.left_succ,self.P(x,old_product))
        same=self.prove(self.eq(product_step)[1],self.eq(left_succ)[1])
        product_step=self.trans(product_step,self.trans(same,self.sym(left_succ)))
        diff_step=self.liftSub(product_step,self.refl(x))
        cancel=self.import_facts(HERE/'sum-subtraction-fragments.json',
            ['subtraction_add_cancel'])['subtraction_add_cancel']
        diff_step=self.trans(diff_step,self.inst(cancel,self.P(x,self.cp(self.S,old_product))))
        lower=self.prove(self.C(positive,self.T),self.one)
        step=self.liftSub(lower,self.liftN(self.liftN(diff_step)))
        step=self.trans(step,self.prove(self.eq(step)[1],self.Z))
        step=self.deep_align(step,self.C(f,self.T),self.C(self.Z,self.T))
        result=self.cases(f,self.Z,base,step)
        return self.inst(result,self.P(self.R,self.L))

    def division_upper(self):
        raw,predicate,all_prefix,count,total,division=self.division_terms()
        value=self.import_facts(HERE/'sum-witness-failure-value.json.gz',
            ['count_failure_value'],{'witness_predicate_body':raw})['count_failure_value']
        value=self.deep_align(value,self.cp(predicate,self.pp(count,self.R)),self.cp(all_prefix,self.T))
        prefix=self.import_facts(HERE/'sum-division-prefix.json.gz',
            ['quotient_predicate_prefix'])['quotient_predicate_prefix']
        prefix=self.deep_align(prefix,self.cp(all_prefix,self.T),predicate)
        value=self.trans(value,prefix)
        change=self.canonical_eq(self.right(predicate,self.pair_cong(self.division_count_equation(),self.refl(self.R))))
        value=self.trans(self.sym(change),value)
        value=self.inst(value,self.P(self.L,self.I))
        comparison=self.positive_multiplier_exceeds()
        change=self.liftSub(self.refl(self.nn(self.nn(self.R))),self.liftN(value))
        return self.trans(change,comparison)

    def monotone_prefix(self,raw,monotonicity):
        predicate,all_prefix,_=self.quantifiers(raw)
        next_pred=self.cp(predicate,self.T)
        monotonicity=self.deep_align(monotonicity,self.minus(next_pred,predicate),self.Z)
        recursion=self.recursions(raw)
        f=self.cp(all_prefix,self.T);g=predicate
        base=self.inst(recursion['bounded_all_successor'],self.B)
        changed=self.liftAnd(recursion['bounded_all_zero'],self.refl(self.cp(predicate,self.B)))
        base=self.trans(base,changed)
        base=self.trans(base,self.prove(self.eq(base)[1],self.cp(predicate,self.B)))
        base=self.deep_align(base,self.C(f,self.B),self.C(g,self.B))
        erase=self.pp(self.L,self.cp(self.R,self.R));previous=self.cp(self.L,self.R)
        witness=self.aa(previous,self.cp(next_pred,erase))
        first=self.inst(recursion['bounded_all_successor'],self.T)
        first=self.deep_align(first,self.C(f,self.T),self.C(witness,self.D(f)))
        a,b=[self.boolean(i) for i in range(2)]
        law=self.truth_identity(self.plus(self.aa(a,b),self.minus(b,a)),b,2)
        law=self.inst(law,self.pack([raw,self.cp(raw,self.T)]))
        changed=self.plus_eq(self.refl(self.aa(predicate,next_pred)),monotonicity)
        changed=self.trans(changed,self.prove(self.eq(changed)[1],self.aa(predicate,next_pred)))
        second=self.trans(self.sym(changed),law)
        second=self.deep_align(second,self.C(witness,self.D(g)),self.C(g,self.T))
        return self.mp(self.mp(self.mp(self.ax(19,f,g,witness),base),first),second)

    def quotient_predicate(self):
        index=self.L;x,y=self.cp(self.L,self.R),self.cp(self.R,self.R)
        body=self.minus(self.product(self.cp(self.S,index),y),x)
        return body,self.nn(body)

    def quotient_predicate_monotone(self):
        body,predicate=self.quotient_predicate()
        index=self.L;x,y=self.cp(self.L,self.R),self.cp(self.R,self.R)
        multiple=self.product(self.cp(self.S,index),y)
        mul_step=self.inst(self.ax(7,self.Z,self.R),self.P(self.cp(self.S,index),y))
        changed=self.liftSub(self.liftN(self.liftSub(mul_step,self.refl(x))),self.refl(predicate))
        order=self.import_facts(HERE/'sum-division-order.json.gz',['order_drop_addend'])['order_drop_addend']
        order=self.inst(order,self.P(multiple,self.P(x,y)))
        result=self.trans(changed,order)
        return self.deep_align(result,self.minus(self.cp(predicate,self.T),predicate),self.Z)

    def order_drop_addend(self):
        # Coordinates are (a,(c,b)); diagonal descent uses a,c and retains b.
        a,c,b=self.coords
        bigger=self.nn(self.minus(self.plus(a,b),c))
        smaller=self.nn(self.minus(a,c))
        f=self.minus(bigger,smaller)
        face0=self.prove(self.C(f,self.zeros[0]),self.Z)
        rewrite=self.liftSub(self.inst(self.nadd,self.P(a,b)),self.refl(self.nn(a)))
        x,y=[self.boolean(i) for i in range(2)]
        logical=self.truth_identity(self.minus(self.aa(x,y),x),self.Z,2)
        logical=self.inst(logical,self.pack([a,b]))
        face1=self.trans(self.prove(self.C(f,self.zeros[1]),self.eq(rewrite)[0]),
            self.trans(rewrite,logical))
        both=self.pack3([self.cp(self.S,a),self.cp(self.S,c),b])
        additive=self.inst(self.left_succ,self.P(b,a))
        subtraction=self.liftSub(additive,self.refl(self.cp(self.S,c)))
        subtraction=self.trans(subtraction,self.prove(self.eq(subtraction)[1],self.minus(self.plus(a,b),c)))
        num=self.liftN(subtraction)
        den=self.prove(self.nn(self.minus(self.cp(self.S,a),self.cp(self.S,c))),smaller)
        joint=self.liftSub(num,den)
        joint=self.deep_align(joint,self.C(f,both),f)
        return self.zero_pair_parameter(f,face0,face1,joint)


def main():
    p=Division()
    if '--unit' in sys.argv:
        result=p.division_unit()
        neg=lambda a:p.C(p.N,a)
        minus=lambda a,b:p.C(p.SUB,p.P(a,b))
        product=lambda a,b:p.C(p.SUM(p.Z,p.R),p.P(a,b))
        raw=minus(product(p.C(p.S,p.L),p.C(p.R,p.R)),p.C(p.L,p.R))
        division=p.C(p.SUM(p.Z,neg(raw)),p.P(p.L,p.I))
        result=p.deep_align(result,p.C(division,p.P(p.I,p.one)),p.I)
        save(p,{'division_unit_divisor':result},'sum-division-unit')
        return
    if '--upper' in sys.argv:
        result=p.division_upper()
        neg=lambda a:p.C(p.N,a)
        minus=lambda a,b:p.C(p.SUB,p.P(a,b))
        product=lambda a,b:p.C(p.SUM(p.Z,p.R),p.P(a,b))
        raw=minus(product(p.C(p.S,p.L),p.C(p.R,p.R)),p.C(p.L,p.R))
        division=p.C(p.SUM(p.Z,neg(raw)),p.P(p.L,p.I))
        goal=minus(neg(neg(p.R)),neg(neg(minus(product(p.C(p.S,division),p.R),p.L))))
        result=p.deep_align(result,goal,p.Z)
        save(p,{'division_positive_upper_bound':result},'sum-division-upper')
        return
    if '--lower' in sys.argv:
        result=p.division_lower()
        neg=lambda a:p.C(p.N,a)
        minus=lambda a,b:p.C(p.SUB,p.P(a,b))
        product=lambda a,b:p.C(p.SUM(p.Z,p.R),p.P(a,b))
        raw=minus(product(p.C(p.S,p.L),p.C(p.R,p.R)),p.C(p.L,p.R))
        division=p.C(p.SUM(p.Z,neg(raw)),p.P(p.L,p.I))
        result=p.deep_align(result,neg(minus(product(division,p.R),p.L)),p.one)
        zero=p.prove(p.C(division,p.P(p.Z,p.I)),p.Z)
        save(p,{'division_lower_bound':result,'division_zero_numerator':zero},'sum-division-lower')
        return
    if '--prefix' in sys.argv:
        raw,predicate=p.quotient_predicate()
        monotonicity=p.import_facts(HERE/'sum-division-predicate.json.gz',
            ['quotient_predicate_monotone'])['quotient_predicate_monotone']
        result=p.monotone_prefix(raw,monotonicity)
        neg=lambda a:p.C(p.N,a)
        minus=lambda a,b:p.C(p.SUB,p.P(a,b))
        product=lambda a,b:p.C(p.SUM(p.Z,p.R),p.P(a,b))
        raw=minus(product(p.C(p.S,p.L),p.C(p.R,p.R)),p.C(p.L,p.R))
        predicate=neg(raw)
        all_prefix=neg(p.SUM(p.Z,neg(predicate)))
        result=p.deep_align(result,p.C(all_prefix,p.T),predicate)
        save(p,{'quotient_predicate_prefix':result},'sum-division-prefix')
        return
    if '--predicate' in sys.argv:
        result=p.quotient_predicate_monotone()
        neg=lambda a:p.C(p.N,a)
        minus=lambda a,b:p.C(p.SUB,p.P(a,b))
        product=lambda a,b:p.C(p.SUM(p.Z,p.R),p.P(a,b))
        raw=minus(product(p.C(p.S,p.L),p.C(p.R,p.R)),p.C(p.L,p.R))
        predicate=neg(raw)
        result=p.deep_align(result,minus(p.C(predicate,p.T),predicate),p.Z)
        save(p,{'quotient_predicate_monotone':result},'sum-division-predicate')
        return
    result=p.order_drop_addend()
    neg=lambda a:p.C(p.N,a)
    minus=lambda a,b:p.C(p.SUB,p.P(a,b))
    plus=lambda a,b:p.C(p.ADD,p.P(a,b))
    a,c,b=p.L,p.C(p.L,p.R),p.C(p.R,p.R)
    endpoint=minus(neg(minus(plus(a,b),c)),neg(minus(a,c)))
    result=p.deep_align(result,endpoint,p.Z)
    save(p,{'order_drop_addend':result},'sum-division-order')

if __name__=='__main__':main()
