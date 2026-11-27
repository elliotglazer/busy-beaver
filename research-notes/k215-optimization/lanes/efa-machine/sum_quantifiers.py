"""Bounded quantifier Booleanization with explicit frozen20 derivations."""
from sum_bound_quotient import BoundSums,save,HERE
from sum_parameter import sum_congruence


class Quantifiers(BoundSums):
    def __init__(self):
        super().__init__()
        # Retrieve an actual proved line consumed by this existing certificate.
        self.import_facts(HERE/'sum-internal-induction.json',['internal_bounded_induction'])
        nadd=self.E(self.nn(self.plus(self.L,self.R)),self.aa(self.nn(self.L),self.nn(self.R)))
        assert nadd in self.memo,'checked N-add lemma must be present'
        self.nadd=self.memo[nadd]
        self.zero_congruence=self.import_facts(HERE/'sum-zero-congruence.json',
            ['zero_test_congruence'])['zero_test_congruence']
        self.deep_cache={}
    def deep_cart(self,t):
        if t in self.deep_cache:return self.deep_cache[t]
        op,*xs=self.a.nodes[t]
        if op not in ('C','P','SUM'):out=self.refl(t)
        else:
            a,b=[self.deep_cart(x) for x in xs]
            out=self.comp(a,b) if op=='C' else self.pair_cong(a,b) if op=='P' else sum_congruence(self,a,b)
            out=self.trans(out,self.cart(self.eq(out)[1]))
        self.deep_cache[t]=out;return out
    def deep_same(self,a,b):
        x,y=self.deep_cart(a),self.deep_cart(b)
        assert self.eq(x)[1]==self.eq(y)[1],'different deeply normalized terms'
        return self.trans(x,self.sym(y))
    def deep_align(self,proof,left,right):
        a,b=self.eq(proof)
        return self.trans(self.deep_same(left,a),self.trans(proof,self.deep_same(b,right)))
    def either(self,a,b):return self.nn(self.aa(self.nn(a),self.nn(b)))
    def quantifiers(self,raw):
        predicate=self.nn(raw)
        universal=self.nn(self.SUM(self.Z,self.nn(predicate)))
        existential=self.nn(self.nn(self.SUM(self.Z,predicate)))
        return predicate,universal,existential
    def recursions(self,raw):
        predicate,universal,existential=self.quantifiers(raw)
        bad=self.nn(predicate);bad_sum=self.SUM(self.Z,bad)
        good_sum=self.SUM(self.Z,predicate)
        ub=self.liftN(self.ax(6,self.Z,bad))
        ub=self.trans(ub,self.prove(self.eq(ub)[1],self.one))
        us=self.liftN(self.ax(7,self.Z,bad))
        us=self.trans(us,self.inst(self.nadd,self.P(bad_sum,bad)))
        us=self.trans(us,self.liftAnd(self.refl(universal),self.inst(self.boolean_n3,raw)))
        vb=self.liftN(self.liftN(self.ax(6,self.Z,predicate)))
        vb=self.trans(vb,self.prove(self.eq(vb)[1],self.Z))
        vs=self.liftN(self.liftN(self.ax(7,self.Z,predicate)))
        vs=self.trans(vs,self.liftN(self.inst(self.nadd,self.P(good_sum,predicate))))
        rewrite=self.liftN(self.liftAnd(self.inst(self.boolean_n3,good_sum),self.refl(self.nn(predicate))))
        vs=self.trans(vs,self.sym(rewrite))
        return { 'bounded_all_zero':self.align(ub,self.C(universal,self.B),self.one),
            'bounded_all_successor':self.align(us,self.C(universal,self.T),self.aa(universal,predicate)),
            'bounded_exists_zero':self.align(vb,self.C(existential,self.B),self.Z),
            'bounded_exists_successor':self.align(vs,self.C(existential,self.T),self.either(existential,predicate)) }
    def forall_intro(self,raw,predicate_true):
        predicate,universal,_=self.quantifiers(raw)
        predicate_true=self.align(predicate_true,predicate,self.one)
        bad_zero=self.liftN(predicate_true)
        bad_zero=self.trans(bad_zero,self.prove(self.eq(bad_zero)[1],self.Z))
        history=sum_congruence(self,self.refl(self.Z),bad_zero)
        history=self.trans(history,self.zero_sum(self.Z))
        history=self.trans(history,self.prove(self.eq(history)[1],self.Z))
        result=self.liftN(history)
        return self.trans(result,self.prove(self.eq(result)[1],self.one))
    def recursive_rules(self,raw,recursions):
        predicate,universal,existential=self.quantifiers(raw)
        a,b=self.boolean(0),self.boolean(1)
        bad_sum=self.SUM(self.Z,self.nn(predicate));good_sum=self.SUM(self.Z,predicate)
        all_args=self.P(bad_sum,self.P(raw,self.Z))
        exists_args=self.P(self.nn(good_sum),self.P(raw,self.Z))
        us=recursions['bounded_all_successor'];vs=recursions['bounded_exists_successor']
        facts={}
        for label,which in [('forall_prefix_elimination',a),('forall_last_elimination',b)]:
            lemma=self.truth_identity(self.minus(self.aa(a,b),which),self.Z,2)
            instance=self.inst(lemma,all_args)
            target=universal if which==a else predicate
            facts[label]=self.trans(self.liftSub(us,self.refl(target)),instance)
        for label,which in [('exists_prefix_introduction',a),('exists_last_introduction',b)]:
            lemma=self.truth_identity(self.minus(which,self.either(a,b)),self.Z,2)
            instance=self.inst(lemma,exists_args)
            target=existential if which==a else predicate
            facts[label]=self.trans(self.liftSub(self.refl(target),vs),instance)
        return facts
    def duality(self,raw):
        # not(all not p) equals the chosen NN(sum p) existential translation.
        change=sum_congruence(self,self.refl(self.Z),self.inst(self.boolean_n3,raw))
        return self.liftN(self.liftN(change))
    def exists_last(self,raw,assignment,predicate_true,recursion=None):
        predicate,_,existential=self.quantifiers(raw)
        predicate_true=self.align(predicate_true,self.cp(predicate,assignment),self.one)
        recursion=self.recursions(raw)['bounded_exists_successor'] if recursion is None else recursion
        result=self.inst(recursion,assignment)
        change=self.liftN(self.liftAnd(self.refl(self.nn(self.cp(existential,assignment))),self.liftN(predicate_true)))
        result=self.trans(result,change)
        return self.trans(result,self.prove(self.eq(result)[1],self.one))
    def nested_example(self):
        # For every j<n, witness i=j proves exists i<S(j), i=j.
        raw=self.mismatch(self.L,self.R)
        assignment=self.P(self.I,self.I)
        reflexive=self.prove(self.cp(self.nn(raw),assignment),self.one)
        inner=self.exists_last(raw,assignment,reflexive)
        body=self.inst(inner,self.L)
        body_term=self.eq(body)[0];body_raw=self.get_neg(body_term)
        assert body_raw is not None
        return self.forall_intro(body_raw,body)
    def guard_chain(self,first,second,raw_a,raw_b,raw_c):
        """Consume proved Boolean implications a<=b and b<=c."""
        a,b,c=[self.boolean(i) for i in range(3)]
        mask=self.nn(self.plus(self.minus(a,b),self.minus(b,c)))
        template=self.truth_identity(self.aa(self.minus(a,c),mask),self.Z,3)
        argument=self.P(raw_a,self.P(raw_b,self.P(raw_c,self.Z)))
        instance=self.inst(template,argument)
        a,b,c=[self.nn(raw) for raw in (raw_a,raw_b,raw_c)]
        first=self.align(first,self.minus(a,b),self.Z)
        second=self.align(second,self.minus(b,c),self.Z)
        zero=self.plus_eq(first,second)
        zero=self.trans(zero,self.prove(self.eq(zero)[1],self.Z))
        one=self.liftN(zero)
        one=self.trans(one,self.prove(self.eq(one)[1],self.one))
        change=self.liftAnd(self.refl(self.minus(a,c)),one)
        change=self.trans(change,self.prove(self.eq(change)[1],self.minus(a,c)))
        return self.trans(self.sym(change),instance)
    def negate_guard(self,guard,a,b,antecedent_raw):
        second=self.inst(self.zero_congruence,self.P(a,b))
        return self.guard_chain(guard,second,antecedent_raw,self.mismatch(a,b),
            self.mismatch(self.nn(a),self.nn(b)))
    def quantifier_bound(self,raw,index_guard,universal=True):
        predicate=self.nn(raw);a,b,x=self.coords
        ja,jb=self.pp(a,x),self.pp(b,x)
        antecedent=self.mismatch(a,b)
        if universal:
            index_guard=self.negate_guard(index_guard,self.cp(predicate,ja),self.cp(predicate,jb),antecedent)
        summand=self.nn(predicate) if universal else predicate
        result=self.bound_guard(self.Z,summand,index_guard)
        total=self.SUM(self.Z,summand)
        left,right=self.cp(total,ja),self.cp(total,jb)
        result=self.negate_guard(result,left,right,antecedent)
        if not universal:result=self.negate_guard(result,self.nn(left),self.nn(right),antecedent)
        return result
    def quantifier_context(self,raw_left,raw_right,condition_raw,body_guard,universal=True):
        left,right=self.nn(raw_left),self.nn(raw_right)
        antecedent=self.cp(condition_raw,self.R)
        if universal:body_guard=self.negate_guard(body_guard,left,right,antecedent)
        h,k=(self.nn(left),self.nn(right)) if universal else (left,right)
        initial=self.prove(self.minus(self.nn(condition_raw),self.eqfn(self.Z,self.Z)),self.Z)
        result=self.guarded_context(self.Z,self.Z,h,k,condition_raw,initial,body_guard)
        a,b=self.SUM(self.Z,h),self.SUM(self.Z,k)
        result=self.negate_guard(result,a,b,antecedent)
        if not universal:result=self.negate_guard(result,self.nn(a),self.nn(b),antecedent)
        return result


def main():
    p=Quantifiers();raw=p.V('bounded_predicate_body')
    facts=p.recursions(raw)
    facts.update(p.recursive_rules(raw,facts))
    facts['bounded_exists_duality']=p.duality(raw)
    facts['nested_bounded_witness']=p.nested_example()
    # Freeze raw expanded definitions; proof normalization is not checker syntax.
    neg=lambda t:p.C(p.N,t)
    conjunction=lambda a,b:p.C(p.SUB,p.P(a,neg(b)))
    disjunction=lambda a,b:neg(conjunction(neg(a),neg(b)))
    predicate=neg(raw)
    universal=neg(p.SUM(p.Z,neg(predicate)))
    existential=neg(neg(p.SUM(p.Z,predicate)))
    targets={'bounded_all_zero':(p.C(universal,p.B),p.one),
        'bounded_all_successor':(p.C(universal,p.T),conjunction(universal,predicate)),
        'bounded_exists_zero':(p.C(existential,p.B),p.Z),
        'bounded_exists_successor':(p.C(existential,p.T),disjunction(existential,predicate))}
    minus=lambda a,b:p.C(p.SUB,p.P(a,b))
    targets.update({'forall_prefix_elimination':(minus(p.C(universal,p.T),universal),p.Z),
        'forall_last_elimination':(minus(p.C(universal,p.T),predicate),p.Z),
        'exists_prefix_introduction':(minus(existential,p.C(existential,p.T)),p.Z),
        'exists_last_introduction':(minus(predicate,p.C(existential,p.T)),p.Z)})
    targets['bounded_exists_duality']=(neg(neg(p.SUM(p.Z,neg(neg(predicate))))),existential)
    relation=neg(p.mismatch(p.L,p.R))
    inner_sum=p.SUM(p.Z,relation)
    inner=neg(neg(p.C(inner_sum,p.P(p.C(p.S,p.L),p.L))))
    nested=neg(p.SUM(p.Z,neg(inner)))
    targets['nested_bounded_witness']=(nested,p.one)
    facts={k:p.deep_align(v,*targets[k]) for k,v in facts.items()}
    save(p,facts,'sum-bounded-quantifiers')

if __name__=='__main__':main()
