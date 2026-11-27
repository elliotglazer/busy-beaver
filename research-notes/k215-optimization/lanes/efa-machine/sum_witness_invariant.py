"""Uniform first-failure-count invariants in the frozen20 algebra."""
import sys
from sum_quantifiers import Quantifiers,save,HERE


class Witness(Quantifiers):
    def normalize(self,t):
        out=super().normalize(t)
        current=self.eq(out)[1];node=self.a.nodes[current]
        if node[0]=='C':
            function,arg=node[1:];fn,an=self.a.nodes[function],self.a.nodes[arg]
            if fn[0]=='SUM' and an[0]=='P':
                initial,body=fn[1:];index,param=an[1:];ind=self.a.nodes[index]
                rewrite=None
                if index==self.Z:rewrite=self.inst(self.ax(6,initial,body),param)
                elif ind[0]=='C' and ind[1]==self.S:
                    rewrite=self.inst(self.ax(7,initial,body),self.P(ind[2],param))
                if rewrite is not None:
                    out=self.trans(out,self.trans(rewrite,self.normalize(self.eq(rewrite)[1])))
                    self.norm_cache[t]=out
        return out

    def select(self,bit,yes,no):
        return self.plus(self.product(bit,yes),self.product(self.nn(bit),no))

    def select_cong(self,bit,yes,no):
        def product_cong(a,b):return self.canonical_eq(self.right(self.mul,self.pair_cong(a,b)))
        return self.plus_eq(product_cong(bit,yes),product_cong(self.liftN(bit),no))

    def selection_laws(self,function=None):
        bit=self.nn(self.L);yes=self.cp(self.L,self.R);no=self.cp(self.L,self.cp(self.R,self.R))
        param=self.cp(self.R,self.cp(self.R,self.R))
        duplicate=self.truth_identity(self.select(bit,yes,yes),yes,1)
        increment=self.truth_identity(self.cp(self.S,self.select(bit,yes,no)),
            self.select(bit,self.cp(self.S,yes),self.cp(self.S,no)),1)
        raw=self.V('selector_function') if function is None else function
        context=self.truth_identity(self.cp(raw,self.pp(self.select(bit,yes,no),param)),
            self.select(bit,self.cp(raw,self.pp(yes,param)),self.cp(raw,self.pp(no,param))),1)
        return duplicate,increment,context

    def pack(self,items):
        out=self.Z
        for item in reversed(items):out=self.P(item,out)
        return out

    def count_true_prefix(self,raw):
        """Prove A(C(n,x),x)=1 using literal conditional substitution."""
        predicate,all_prefix,_=self.quantifiers(raw)
        recursions=self.recursions(raw);next_all=self.cp(all_prefix,self.T)
        count=self.SUM(self.Z,next_all)
        f=self.cp(all_prefix,self.pp(count,self.R))
        chosen=self.import_facts(HERE/'sum-witness-selection.json.gz',
            ['literal_count_selection'],{'witness_predicate_body':raw})['literal_count_selection']
        chosen=self.deep_align(chosen,self.select(all_prefix,count,self.L),self.L)
        base_argument=self.pair_cong(self.ax(6,self.Z,next_all),self.prove(self.C(self.R,self.B),self.I))
        base=self.canonical_eq(self.right(all_prefix,base_argument))
        base=self.trans(base,self.canonical_eq(recursions['bounded_all_zero']))
        base=self.deep_align(base,self.C(f,self.B),self.C(self.one,self.B))

        bit=self.boolean(0);c=self.projection(1)
        increment=self.truth_identity(self.plus(c,bit),self.select(bit,self.cp(self.S,c),c),1)
        changed=self.trans(self.ax(7,self.Z,next_all),self.inst(increment,self.pack([self.get_neg(next_all),count])))
        changed=self.canonical_eq(self.right(all_prefix,self.pair_cong(changed,self.refl(self.R))))
        step=self.deep_align(changed,self.C(f,self.T),self.eq(changed)[1])
        duplicate,_,context=self.selection_laws(all_prefix)
        context=self.inst(context,self.P(self.get_neg(next_all),self.P(self.cp(self.S,count),self.P(count,self.R))))
        step=self.trans(step,context)

        # Because next_all=And(all_prefix,predicate), a selection under
        # next_all may replace c by Select(all_prefix,c,n).  This is proved
        # by the two Boolean cases before applying the arbitrary function.
        a,b=[self.boolean(i) for i in range(2)]
        c,n,z,param=[self.projection(i) for i in range(2,6)]
        ab=self.aa(a,b)
        apply=lambda value:self.cp(all_prefix,self.pp(self.cp(self.S,value),param))
        replace=self.truth_identity(self.select(ab,apply(c),z),
            self.select(ab,apply(self.select(a,c,n)),z),2)
        args=self.pack([self.get_neg(all_prefix),raw,count,self.L,f,self.R])
        before=self.select_cong(recursions['bounded_all_successor'],
            self.refl(self.cp(all_prefix,self.pp(self.cp(self.S,count),self.R))),self.refl(f))
        step=self.trans(step,before)
        step=self.trans(step,self.inst(replace,args))
        lifted=self.canonical_eq(self.right(all_prefix,self.pair_cong(
            self.canonical_eq(self.right(self.S,chosen)),self.refl(self.R))))
        changed=self.select_cong(self.sym(recursions['bounded_all_successor']),lifted,self.refl(f))
        step=self.trans(step,changed)
        z=self.projection(1)
        selected_bit=self.truth_identity(self.select(bit,bit,z),self.select(bit,self.one,z),1)
        step=self.trans(step,self.inst(selected_bit,self.pack([self.get_neg(next_all),f])))
        erase=self.pp(self.L,self.cp(self.R,self.R));previous=self.cp(self.L,self.R)
        witness=self.select(self.cp(next_all,erase),self.one,previous)
        first=self.deep_align(step,self.C(f,self.T),self.C(witness,self.D(f)))
        second=self.inst(duplicate,self.pack([self.get_neg(next_all),self.one]))
        second=self.deep_align(second,self.C(witness,self.D(self.one)),self.C(self.one,self.T))
        return self.mp(self.mp(self.mp(self.ax(19,f,self.one,witness),base),first),second)

    def count_failure_value(self,raw):
        """Prove P(C(n,x),x)=A(n+1,x), exposing the first false value."""
        predicate,all_prefix,_=self.quantifiers(raw)
        recursions=self.recursions(raw);next_all=self.cp(all_prefix,self.T)
        count=self.SUM(self.Z,next_all)
        f=self.cp(next_all,self.pp(count,self.R));g=next_all
        chosen=self.import_facts(HERE/'sum-witness-selection.json.gz',
            ['literal_count_selection'],{'witness_predicate_body':raw})['literal_count_selection']
        chosen=self.deep_align(chosen,self.select(all_prefix,count,self.L),self.L)
        base_arg=self.pair_cong(self.ax(6,self.Z,next_all),self.prove(self.C(self.R,self.B),self.I))
        base=self.canonical_eq(self.right(next_all,base_arg))
        base=self.deep_align(base,self.C(f,self.B),self.C(g,self.B))

        bit=self.boolean(0);c=self.projection(1)
        increment=self.truth_identity(self.plus(c,bit),self.select(bit,self.cp(self.S,c),c),1)
        changed=self.trans(self.ax(7,self.Z,next_all),self.inst(increment,self.pack([self.get_neg(next_all),count])))
        changed=self.canonical_eq(self.right(next_all,self.pair_cong(changed,self.refl(self.R))))
        step=self.deep_align(changed,self.C(f,self.T),self.eq(changed)[1])
        _,_,context=self.selection_laws(next_all)
        context=self.inst(context,self.P(self.get_neg(next_all),self.P(self.cp(self.S,count),self.P(count,self.R))))
        step=self.trans(step,context)

        a,b=[self.boolean(i) for i in range(2)]
        c,n,z,param=[self.projection(i) for i in range(2,6)]
        ab=self.aa(a,b)
        apply=lambda value:self.cp(next_all,self.pp(self.cp(self.S,value),param))
        replace=self.truth_identity(self.select(ab,apply(c),z),
            self.select(ab,apply(self.select(a,c,n)),z),2)
        args=self.pack([self.get_neg(all_prefix),raw,count,self.L,f,self.R])
        before=self.select_cong(recursions['bounded_all_successor'],
            self.refl(self.cp(next_all,self.pp(self.cp(self.S,count),self.R))),self.refl(f))
        step=self.trans(step,before)
        step=self.trans(step,self.inst(replace,args))
        lifted=self.canonical_eq(self.right(next_all,self.pair_cong(
            self.canonical_eq(self.right(self.S,chosen)),self.refl(self.R))))
        step=self.trans(step,self.select_cong(self.sym(recursions['bounded_all_successor']),lifted,self.refl(f)))
        erase=self.pp(self.L,self.cp(self.R,self.R));previous=self.cp(self.L,self.R)
        next_next=self.cp(next_all,self.T)
        witness=self.select(self.cp(next_all,erase),self.cp(next_next,erase),previous)
        first=self.deep_align(step,self.C(f,self.T),self.C(witness,self.D(f)))
        recursion_next=self.inst(recursions['bounded_all_successor'],self.T)
        selector_next=self.select_cong(self.refl(next_all),recursion_next,self.refl(next_all))
        law=self.truth_identity(self.select(a,self.aa(a,b),a),self.aa(a,b),2)
        law=self.inst(law,self.pack([self.get_neg(next_all),self.cp(raw,self.T)]))
        second=self.trans(selector_next,self.trans(law,self.sym(recursion_next)))
        second=self.deep_align(second,self.C(witness,self.D(g)),self.C(g,self.T))
        future=self.mp(self.mp(self.mp(self.ax(19,f,g,witness),base),first),second)

        # A(C)=1 turns its successor recursion into P(C)=A(C+1).
        true_prefix=self.import_facts(HERE/'sum-witness-count-prefix.json.gz',
            ['count_is_true_prefix'],{'witness_predicate_body':raw})['count_is_true_prefix']
        true_prefix=self.deep_align(true_prefix,self.cp(all_prefix,self.pp(count,self.R)),self.one)
        at_count=self.inst(recursions['bounded_all_successor'],self.P(count,self.R))
        at_count=self.trans(at_count,self.liftAnd(true_prefix,self.refl(self.cp(predicate,self.pp(count,self.R)))))
        at_count=self.trans(at_count,self.prove(self.eq(at_count)[1],self.cp(predicate,self.pp(count,self.R))))
        return self.trans(self.sym(at_count),future)

    def literal_count_selection(self,raw):
        predicate,all_prefix,_=self.quantifiers(raw)
        recursions=self.recursions(raw);next_all=self.cp(all_prefix,self.T)
        count=self.SUM(self.Z,next_all)
        f=self.select(all_prefix,count,self.L)
        base=self.select_cong(recursions['bounded_all_zero'],self.ax(6,self.Z,next_all),
            self.prove(self.C(self.L,self.B),self.Z))
        base=self.trans(base,self.prove(self.eq(base)[1],self.Z))
        base=self.deep_align(base,self.C(f,self.B),self.C(self.L,self.B))
        next_change=self.select_cong(self.refl(next_all),self.ax(7,self.Z,next_all),self.refl(self.cp(self.S,self.L)))
        next_change=self.deep_align(next_change,self.C(f,self.T),self.eq(next_change)[1])
        bit_change=self.select_cong(recursions['bounded_all_successor'],
            self.plus_eq(self.refl(count),recursions['bounded_all_successor']),self.refl(self.cp(self.S,self.L)))
        next_change=self.trans(next_change,bit_change)
        a,b=[self.boolean(i) for i in range(2)]
        c,n=self.projection(2),self.projection(3)
        ab=self.aa(a,b)
        law=self.truth_identity(self.select(ab,self.plus(c,ab),self.cp(self.S,n)),
            self.select(ab,self.cp(self.S,self.select(a,c,n)),self.cp(self.S,n)),2)
        args=self.P(self.get_neg(all_prefix),self.P(raw,self.P(count,self.P(self.L,self.Z))))
        next_change=self.trans(next_change,self.inst(law,args))
        next_change=self.trans(next_change,self.select_cong(self.sym(recursions['bounded_all_successor']),
            self.refl(self.cp(self.S,f)),self.refl(self.cp(self.S,self.L))))
        erase=self.pp(self.L,self.cp(self.R,self.R));previous=self.cp(self.L,self.R)
        witness=self.select(self.cp(next_all,erase),self.cp(self.S,previous),self.cp(self.S,self.L))
        first=self.deep_align(next_change,self.C(f,self.T),self.C(witness,self.D(f)))
        duplicate,_,_=self.selection_laws()
        second=self.inst(duplicate,self.P(self.get_neg(next_all),self.P(self.cp(self.S,self.L),self.Z)))
        second=self.deep_align(second,self.C(witness,self.D(self.L)),self.C(self.L,self.T))
        return self.mp(self.mp(self.mp(self.ax(19,f,self.L,witness),base),first),second)
    def boolean_increment_guard(self):
        """For Boolean b: b-E(c+b,Sn)=b-E(c,n)."""
        bit=self.nn(self.L);c,n=self.cp(self.L,self.R),self.cp(self.R,self.R)
        f=self.minus(bit,self.eqfn(self.plus(c,bit),self.cp(self.S,n)))
        g=self.minus(bit,self.eqfn(c,n))
        base=self.prove(self.C(f,self.B),self.C(g,self.B))
        step=self.prove(self.C(f,self.T),self.C(g,self.T))
        return self.cases(f,g,base,step)

    def all_prefix_count(self,raw):
        """A(n) implies E(sum i<n A(i+1), n), without equality reflection."""
        predicate,all_prefix,_=self.quantifiers(raw)
        recursions=self.recursions(raw)
        next_all=self.cp(all_prefix,self.T)
        count=self.SUM(self.Z,next_all)
        relation=self.eqfn(count,self.L)
        defect=self.minus(all_prefix,relation)
        count_base=self.ax(6,self.Z,next_all)
        equality_base=self.liftN(self.mismatch_cong(count_base,self.prove(self.C(self.L,self.B),self.Z)))
        equality_base=self.trans(equality_base,self.prove(self.eq(equality_base)[1],self.one))
        defect_base=self.liftSub(recursions['bounded_all_zero'],equality_base)
        defect_base=self.trans(defect_base,self.prove(self.eq(defect_base)[1],self.Z))
        base=self.deep_align(defect_base,self.C(defect,self.B),self.C(self.Z,self.B))

        # The SUM recurrence changes c to c+b and n to S(n).  The separately
        # checked prerequisite removes this synchronized increment under b.
        increment=self.import_facts(HERE/'sum-witness-prerequisite.json.gz',
            ['boolean_increment_guard'])['boolean_increment_guard']
        next_raw=self.get_neg(next_all)
        assert next_raw is not None
        synchronized=self.inst(increment,self.P(next_raw,self.P(count,self.L)))
        count_step=self.ax(7,self.Z,next_all)
        equality_step=self.liftN(self.mismatch_cong(count_step,self.refl(self.cp(self.S,self.L))))
        step=self.liftSub(self.refl(next_all),equality_step)
        step=self.deep_align(step,self.C(defect,self.T),self.eq(synchronized)[0])
        step=self.trans(step,synchronized)
        step=self.trans(step,self.liftSub(recursions['bounded_all_successor'],self.refl(relation)))

        # Boolean distribution gives the precise homogeneous defect recurrence.
        a,b,q=[self.boolean(i) for i in range(3)]
        distribution=self.truth_identity(self.minus(self.aa(a,b),q),self.aa(self.minus(a,q),b),3)
        all_raw=self.get_neg(all_prefix)
        args=self.P(all_raw,self.P(raw,self.P(self.mismatch(count,self.L),self.Z)))
        distribution=self.inst(distribution,args)
        step=self.trans(step,distribution)
        erase=self.pp(self.L,self.cp(self.R,self.R));previous=self.cp(self.L,self.R)
        witness=self.aa(previous,self.cp(predicate,erase))
        first=self.deep_align(step,self.C(defect,self.T),self.C(witness,self.D(defect)))
        second=self.prove(self.C(witness,self.D(self.Z)),self.C(self.Z,self.T))
        return self.mp(self.mp(self.mp(self.ax(19,defect,self.Z,witness),base),first),second)


def main():
    p=Witness()
    if '--failure-value' in sys.argv:
        raw=p.V('witness_predicate_body');result=p.count_failure_value(raw)
        neg=lambda a:p.C(p.N,a)
        all_prefix=neg(p.SUM(p.Z,neg(neg(raw))))
        count=p.SUM(p.Z,p.C(all_prefix,p.T))
        result=p.deep_align(result,p.C(neg(raw),p.P(count,p.R)),p.C(all_prefix,p.T))
        save(p,{'count_failure_value':result},'sum-witness-failure-value')
        return
    if '--count-prefix' in sys.argv:
        raw=p.V('witness_predicate_body');result=p.count_true_prefix(raw)
        neg=lambda a:p.C(p.N,a)
        all_prefix=neg(p.SUM(p.Z,neg(neg(raw))))
        count=p.SUM(p.Z,p.C(all_prefix,p.T))
        result=p.deep_align(result,p.C(all_prefix,p.P(count,p.R)),p.one)
        save(p,{'count_is_true_prefix':result},'sum-witness-count-prefix')
        return
    if '--selection' in sys.argv:
        raw=p.V('witness_predicate_body');result=p.literal_count_selection(raw)
        neg=lambda a:p.C(p.N,a)
        plus=lambda a,b:p.C(p.ADD,p.P(a,b))
        product=lambda a,b:p.C(p.SUM(p.Z,p.R),p.P(a,b))
        selection=lambda b,a,c:plus(product(b,a),product(neg(b),c))
        all_prefix=neg(p.SUM(p.Z,neg(neg(raw))))
        count=p.SUM(p.Z,p.C(all_prefix,p.T))
        result=p.deep_align(result,selection(all_prefix,count,p.L),p.L)
        save(p,{'literal_count_selection':result},'sum-witness-selection')
        return
    if '--invariant' in sys.argv:
        raw=p.V('witness_predicate_body');result=p.all_prefix_count(raw)
        neg=lambda a:p.C(p.N,a)
        minus=lambda a,b:p.C(p.SUB,p.P(a,b))
        plus=lambda a,b:p.C(p.ADD,p.P(a,b))
        relation=lambda a,b:neg(plus(minus(a,b),minus(b,a)))
        all_prefix=neg(p.SUM(p.Z,neg(neg(raw))))
        count=p.SUM(p.Z,p.C(all_prefix,p.T))
        result=p.deep_align(result,minus(all_prefix,relation(count,p.L)),p.Z)
        save(p,{'all_prefix_count_invariant':result},'sum-witness-invariant')
        return
    result=p.boolean_increment_guard()
    neg=lambda a:p.C(p.N,a)
    minus=lambda a,b:p.C(p.SUB,p.P(a,b))
    plus=lambda a,b:p.C(p.ADD,p.P(a,b))
    eq=lambda a,b:neg(p.mismatch(a,b))
    bit=neg(p.L);c,n=p.C(p.L,p.R),p.C(p.R,p.R)
    left=minus(bit,eq(plus(c,bit),p.C(p.S,n)))
    right=minus(bit,eq(c,n))
    result=p.deep_align(result,left,right)
    save(p,{'boolean_increment_guard':result},'sum-witness-prerequisite')

if __name__=='__main__':main()
