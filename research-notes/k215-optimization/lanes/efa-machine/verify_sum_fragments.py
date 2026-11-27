"""Independent replay of symbolic proofs against the frozen20 sum schemas.
No imports from the proof generator, no arithmetic normalization or proof search.
"""
from pathlib import Path
import json,hashlib,copy,sys,gzip


def verify(cert,boolean=False,induction=False,parameter=False,subtraction=False,diagonal=False,zero_congruence=False,transitivity=False,quotient=False,subtraction_quotient=False,exponent_quotient=False,sum_context=False,sum_bound=False,quantifiers=False,quantifier_transport=False,offset=False,arbitrary_index=False,induction_calibration=False,witness=False,witness_instance=False,division=False,quantifier_witness=False,ea_order=False):
    assert cert['format']=='efa-sum-symbolic-AX-MP-v1'
    assert cert['schemas']==20 and cert['extra_axioms']==[]
    nodes=list(cert['nodes']);original_node_count=len(nodes);ids={};sort=[]
    for i,raw in enumerate(nodes):
        node=tuple(raw);op=node[0]
        assert node not in ids
        if op in ('Z','S','L','R','ADD','SUB','EXP'):
            assert len(node)==1;kind='term'
        elif op=='parameter':
            assert len(node)==2 and isinstance(node[1],str);kind='term'
        else:
            assert len(node)==3
            for child in node[1:]:assert type(child) is int and 0<=child<i
            if op in ('C','P','SUM'):
                assert all(sort[x]=='term' for x in node[1:]);kind='term'
            elif op=='E':
                assert all(sort[x]=='term' for x in node[1:]);kind='formula'
            else:
                assert op=='Imp' and all(sort[x]=='formula' for x in node[1:]);kind='formula'
        sort.append(kind);ids[node]=i
    def n(op,*args):return ids[(op,*args)]
    z,s,l,r,add,sub,exp=[n(x) for x in ('Z','S','L','R','ADD','SUB','EXP')]
    c=lambda a,b:n('C',a,b);p=lambda a,b:n('P',a,b);sm=lambda a,b:n('SUM',a,b)
    eq=lambda a,b:n('E',a,b);im=lambda a,b:n('Imp',a,b)
    ident=p(l,r);base=p(z,ident);step=p(c(s,l),r);d=lambda f:p(l,p(f,r))
    def ax(i,a,b,h):
        if i==0:return eq(c(c(a,b),h),c(a,c(b,h)))
        if i==1:return eq(c(a,ident),a)
        if i==2:return eq(c(z,a),z)
        if i==3:return eq(c(l,p(a,b)),a)
        if i==4:return eq(c(r,p(a,b)),b)
        if i==5:return eq(p(c(l,a),c(r,a)),a)
        if i==6:return eq(c(sm(a,b),base),a)
        if i==7:return eq(c(sm(a,b),step),c(add,p(sm(a,b),b)))
        if i==8:return eq(c(add,p(ident,z)),ident)
        if i==9:return eq(c(add,p(l,c(s,r))),c(s,add))
        if i==10:return eq(c(sub,p(ident,z)),ident)
        if i==11:return eq(c(sub,p(z,ident)),z)
        if i==12:return eq(c(sub,p(c(s,l),c(s,r))),sub)
        if i==13:return eq(c(exp,z),c(s,z))
        if i==14:return eq(c(exp,s),c(add,p(exp,exp)))
        if i==15:return im(eq(h,a),im(eq(h,b),eq(a,b)))
        if i==16:return im(eq(a,b),eq(c(a,h),c(b,h)))
        if i==17:return im(eq(a,b),eq(c(h,a),c(h,b)))
        if i==18:return im(eq(c(l,a),c(l,b)),im(eq(c(r,a),c(r,b)),eq(a,b)))
        if i==19:return im(eq(c(a,base),c(b,base)),im(eq(c(a,step),c(h,d(a))),im(eq(c(h,d(b)),c(b,step)),eq(a,b))))
        raise AssertionError('outside frozen20schemas')
    values=[];used=set()
    for row in cert['proof']:
        if row[0]=='AX':
            assert len(row)==5 and type(row[1]) is int and 0<=row[1]<20
            for arg in row[2:]:assert type(arg) is int and 0<=arg<len(nodes) and sort[arg]=='term'
            value=ax(*row[1:]);used.add(row[1])
        else:
            assert row[0]=='MP' and len(row)==3
            for arg in row[1:]:assert type(arg) is int and 0<=arg<len(values)
            major,minor=values[row[1]],values[row[2]]
            node=nodes[major];assert node[0]=='Imp' and node[1]==minor
            value=node[2]
        values.append(value)
    one=c(s,z);nt=c(sub,p(one,ident))
    if not any((boolean,induction,parameter,subtraction,diagonal,zero_congruence,transitivity,quotient,subtraction_quotient,exponent_quotient,sum_context,sum_bound,quantifiers,quantifier_transport,offset,arbitrary_index,induction_calibration,witness,division,quantifier_witness,ea_order)):
        pred=c(sub,p(ident,one))
        expected={
          'predecessor_successor':eq(c(pred,s),ident),
          'zero_test_zero':eq(c(nt,z),one),
          'zero_test_successor':eq(c(nt,s),z),
          'addition_left_zero':eq(c(add,p(z,ident)),ident),
          'subtraction_diagonal':eq(c(sub,p(ident,ident)),z)}
    if boolean:
        neg=lambda x:c(nt,x)
        band=lambda x,y:c(sub,p(x,neg(y)))
        bimp=lambda x,y:neg(c(sub,p(x,y)))
        a,b,h=neg(l),neg(c(l,r)),neg(c(c(l,r),r))
        expected={
          'internal_induction_step_boolean':eq(band(band(a,bimp(b,h)),neg(h)),band(band(a,neg(b)),neg(h))),
          'modus_ponens_boolean':eq(band(a,bimp(a,b)),band(a,b))}
    if induction:
        # Canonical C/P notation fixes the statement only. Every proof line above
        # was checked literally against the frozen schemas, without this reducer.
        def put(op,*args):
            key=(op,*args)
            if key not in ids:ids[key]=len(nodes);nodes.append(list(key))
            return ids[key]
        cache={}
        def canon(t):
            if t in cache:return cache[t]
            op,*xs=nodes[t]
            out=t
            if op in ('C','P'):
                a,b=map(canon,xs);an,bn=nodes[a],nodes[b]
                out=put(op,a,b)
                if op=='C':
                    if a==z:out=z
                    elif b==ident:out=a
                    elif a==l and bn[0]=='P':out=bn[1]
                    elif a==r and bn[0]=='P':out=bn[2]
                    elif an[0]=='C':out=canon(put('C',an[1],put('C',an[2],b)))
                    elif an[0]=='P':out=canon(put('P',put('C',an[1],b),put('C',an[2],b)))
                elif an[0]=='C' and bn[0]=='C' and an[1]==l and bn[1]==r and an[2]==bn[2]:out=an[2]
            cache[t]=out;return out
        cc=lambda a,b:canon(put('C',a,b))
        pp=lambda a,b:canon(put('P',a,b))
        nn=lambda a:cc(nt,a)
        aa=lambda a,b:cc(sub,pp(a,nn(b)))
        ii=lambda a,b:nn(cc(sub,pp(a,b)))
        raw=n('parameter','predicate_body');pred=nn(raw)
        initial=nn(cc(pred,base));step_bad=nn(ii(pred,cc(pred,step)))
        history=put('SUM',initial,step_bad);condition=nn(history)
        defect=aa(condition,nn(pred))
        erase=pp(l,cc(r,r));previous=cc(l,r)
        witness=aa(previous,nn(cc(cc(pred,step),erase)))
        assert cert['definition_nodes']=={'predicate_body':raw,'predicate':pred,
            'initial_bad':initial,'step_bad':step_bad,'history':history,
            'condition':condition,'defect':defect,'witness':witness}
        expected={'internal_bounded_induction':put('E',ii(condition,pred),one)}
    if parameter:
        a,b,h=[n('parameter',name) for name in ('initial','summand','parameter_map')]
        j=p(l,c(h,r))
        predecessor=c(sub,p(ident,one))
        expected={'sum_parameter_transport':eq(c(sm(a,b),j),sm(c(a,h),c(b,j))),
                  'sum_zero_summand':eq(sm(a,z),c(a,r)),
                  'sum_congruence_example':eq(sm(c(add,p(z,ident)),c(predecessor,s)),sm(ident,ident))}
    if subtraction:
        a,b=c(l,r),c(r,r);pred=c(sub,p(ident,one));mul=sm(z,r)
        expected={
          'subtraction_shift':eq(c(sub,p(c(add,p(a,l)),c(add,p(b,l)))),c(sub,r)),
          'subtraction_add_cancel':eq(c(sub,p(c(add,p(r,l)),l)),r),
          'subtraction_bounded_zero':eq(c(sub,p(l,c(add,p(r,l)))),z),
          'predecessor_decomposition':eq(l,c(add,p(c(pred,l),c(nt,c(nt,l))))),
          'multiplication_one_left':eq(c(mul,p(one,ident)),ident),
          'zero_test_annihilation':eq(c(mul,p(c(nt,l),l)),z),
          'ordinary_subtraction_on_positive_cone':eq(
            c(sub,p(c(add,p(r,l)),c(s,l))),
            c(pred,c(sub,p(c(add,p(r,l)),l)))),
          'ordinary_subtraction_on_negative_cone':eq(
            c(sub,p(l,c(s,c(add,p(r,l))))),
            c(pred,c(sub,p(l,c(add,p(r,l))))))}
    if diagonal:
        g=n('parameter','summand')
        expected={'sum_head_shift':eq(c(sm(z,g),step),c(add,p(c(g,p(z,r)),sm(z,c(g,step)))))}
        if diagonal=='recursion':
            pred=c(sub,p(ident,one))
            a=c(sub,p(l,c(s,r)));b=c(pred,c(sub,p(l,r)))
            expected['ordinary_recursion_zero_difference']=eq(c(add,p(c(sub,p(a,b)),c(sub,p(b,a)))),z)
        elif diagonal=='decomposition':
            a=c(add,p(l,c(sub,p(r,l))));b=c(add,p(r,c(sub,p(l,r))))
            expected['max_decomposition_zero_difference']=eq(c(add,p(c(sub,p(a,b)),c(sub,p(b,a)))),z)
        else:
            failure=c(nt,c(add,p(c(nt,c(sub,p(l,r))),c(nt,c(sub,p(r,l))))))
            expected['subtraction_comparability_zero']=eq(failure,z)
    if zero_congruence:
        delta=lambda a,b:c(add,p(c(sub,p(a,b)),c(sub,p(b,a))))
        expected={'zero_test_congruence':eq(c(sub,p(c(nt,delta(l,r)),c(nt,delta(c(nt,l),c(nt,r))))),z)}
    if transitivity:
        delta=lambda a,b:c(add,p(c(sub,p(a,b)),c(sub,p(b,a))))
        relation=lambda a,b:c(nt,delta(a,b))
        conjunction=lambda a,b:c(sub,p(a,c(nt,b)))
        a,b,h=l,c(l,r),c(r,r)
        failure=conjunction(relation(a,b),conjunction(relation(b,h),c(nt,relation(a,h))))
        expected={'equality_transitivity':eq(failure,z)}
    if quotient:
        delta=lambda a,b:c(add,p(c(sub,p(a,b)),c(sub,p(b,a))))
        relation=lambda a,b:c(nt,delta(a,b))
        plus=lambda a,b:c(add,p(a,b))
        times=lambda a,b:c(sm(z,r),p(a,b))
        a,b,h=l,c(l,r),c(r,r)
        expected={
            'equality_reflexivity':eq(relation(ident,ident),one),
            'equality_symmetry':eq(relation(a,b),relation(b,a)),
            'equality_successor':eq(relation(c(s,a),c(s,b)),relation(a,b)),
            'equality_addition_common':eq(relation(plus(a,h),plus(b,h)),relation(a,b)),
            'equality_multiplication_common':eq(c(sub,p(relation(a,b),relation(times(a,h),times(b,h)))),z)}
        expected['multiplication_commutative']=eq(times(l,r),times(r,l))
        a,b,h,j=l,c(l,r),c(l,c(r,r)),c(r,c(r,r))
        conjunction=lambda a,b:c(sub,p(a,c(nt,b)))
        failure=conjunction(relation(a,b),conjunction(relation(h,j),c(nt,relation(plus(a,h),plus(b,j)))))
        expected['equality_addition_binary']=eq(failure,z)
        minus=lambda a,b:c(sub,p(a,b))
        pred=c(sub,p(ident,one))
        u=minus(a,c(s,b));v=c(pred,minus(a,b))
        x=plus(h,minus(j,h));y=plus(j,minus(h,j))
        expected['zero_diagonal_product_transport']=eq(relation(times(u,x),times(v,y)),one)
    if subtraction_quotient:
        minus=lambda a,b:c(sub,p(a,b))
        plus=lambda a,b:c(add,p(a,b))
        relation=lambda a,b:c(nt,plus(minus(a,b),minus(b,a)))
        a,b,h=l,c(l,r),c(r,r)
        expected={
            'subtraction_first_argument':eq(minus(relation(a,b),relation(minus(a,h),minus(b,h))),z),
            'subtraction_second_argument':eq(minus(relation(a,b),relation(minus(h,a),minus(h,b))),z)}
        a,b,h,j=l,c(l,r),c(l,c(r,r)),c(r,c(r,r))
        pred=minus(ident,one)
        u=minus(a,c(s,b));v=c(pred,minus(a,b))
        x=plus(h,minus(j,h));y=plus(j,minus(h,j))
        expected['zero_diagonal_subtraction_transport']=eq(relation(minus(u,x),minus(v,y)),one)
    if exponent_quotient:
        minus=lambda a,b:c(sub,p(a,b))
        plus=lambda a,b:c(add,p(a,b))
        relation=lambda a,b:c(nt,plus(minus(a,b),minus(b,a)))
        power=lambda a:c(exp,a)
        a,b=l,c(l,r)
        pred=minus(ident,one)
        u=minus(a,c(s,b));v=c(pred,minus(a,b))
        expected={
            'equality_doubling_exact':eq(relation(plus(a,a),plus(b,b)),relation(a,b)),
            'exponent_guard':eq(minus(relation(a,b),relation(power(a),power(b))),z),
            'zero_diagonal_exponent_transport':eq(relation(power(u),power(v)),one)}
    if sum_context:
        minus=lambda a,b:c(sub,p(a,b))
        plus=lambda a,b:c(add,p(a,b))
        relation=lambda a,b:c(nt,plus(minus(a,b),minus(b,a)))
        pred=minus(ident,one)
        h=minus(l,c(s,r));k=c(pred,minus(l,r))
        expected={'sum_quotient_context':eq(relation(sm(z,h),sm(z,k)),one)}
    if sum_bound:
        minus=lambda a,b:c(sub,p(a,b))
        plus=lambda a,b:c(add,p(a,b))
        relation=lambda a,b:c(nt,plus(minus(a,b),minus(b,a)))
        a,b,x=l,c(l,r),c(r,r)
        total=sm(z,add)
        left,right=c(total,p(a,x)),c(total,p(b,x))
        expected={'sum_bound_guard':eq(minus(relation(a,b),relation(left,right)),z)}
        pa,pb=c(l,r),c(r,r)
        h,k=plus(l,pa),plus(l,pb)
        expected['sum_parameter_context_guard']=eq(minus(relation(pa,pb),relation(sm(z,h),sm(z,k))),z)
    if quantifiers:
        neg=lambda a:c(nt,a)
        minus=lambda a,b:c(sub,p(a,b))
        band=lambda a,b:minus(a,neg(b))
        either=lambda a,b:neg(band(neg(a),neg(b)))
        delta=lambda a,b:c(add,p(minus(a,b),minus(b,a)))
        raw=n('parameter','bounded_predicate_body');predicate=neg(raw)
        universal=neg(sm(z,neg(predicate)));existential=neg(neg(sm(z,predicate)))
        relation=neg(delta(l,r))
        inner=neg(neg(c(sm(z,relation),p(c(s,l),l))))
        nested=neg(sm(z,neg(inner)))
        expected={'bounded_all_zero':eq(c(universal,base),one),
            'bounded_all_successor':eq(c(universal,step),band(universal,predicate)),
            'bounded_exists_zero':eq(c(existential,base),z),
            'bounded_exists_successor':eq(c(existential,step),either(existential,predicate)),
            'forall_prefix_elimination':eq(minus(c(universal,step),universal),z),
            'forall_last_elimination':eq(minus(c(universal,step),predicate),z),
            'exists_prefix_introduction':eq(minus(existential,c(existential,step)),z),
            'exists_last_introduction':eq(minus(predicate,c(existential,step)),z),
            'bounded_exists_duality':eq(neg(neg(sm(z,neg(neg(predicate))))),existential),
            'nested_bounded_witness':eq(nested,one)}
    if quantifier_transport:
        neg=lambda a:c(nt,a)
        minus=lambda a,b:c(sub,p(a,b))
        plus=lambda a,b:c(add,p(a,b))
        relation=lambda a,b:neg(plus(minus(a,b),minus(b,a)))
        a,b,x=l,c(l,r),c(r,r)
        predicate=neg(plus(l,r));total=sm(z,neg(predicate))
        ua,ub=neg(c(total,p(a,x))),neg(c(total,p(b,x)))
        h,k=neg(plus(l,c(l,r))),neg(plus(l,c(r,r)))
        va,vb=neg(neg(sm(z,h))),neg(neg(sm(z,k)))
        expected={'forall_bound_representatives':eq(minus(relation(a,b),relation(ua,ub)),z),
            'exists_parameter_representatives':eq(minus(relation(c(l,r),c(r,r)),relation(va,vb)),z)}
    if offset:
        neg=lambda a:c(nt,a)
        minus=lambda a,b:c(sub,p(a,b))
        plus=lambda a,b:c(add,p(a,b))
        relation=lambda a,b:neg(plus(minus(a,b),minus(b,a)))
        a,b=l,c(l,r);pred=minus(ident,one)
        order=minus(neg(neg(minus(b,a))),relation(b,plus(a,c(s,c(pred,minus(b,a))))))
        d,w,x=l,c(l,r),c(r,r)
        raw=n('parameter','bounded_predicate_body');predicate=neg(raw)
        universal=neg(sm(z,neg(predicate)));existential=neg(neg(sm(z,predicate)))
        at=p(plus(w,c(s,d)),x);value=c(predicate,p(w,x))
        expected={'strict_order_witness':eq(order,z),
            'forall_extra_offset':eq(minus(c(universal,at),value),z),
            'exists_extra_offset':eq(minus(value,c(existential,at)),z)}
    if arbitrary_index:
        neg=lambda a:c(nt,a)
        minus=lambda a,b:c(sub,p(a,b))
        plus=lambda a,b:c(add,p(a,b))
        band=lambda a,b:minus(a,neg(b))
        predicate=neg(plus(l,r))
        witness,bound,param=l,c(l,r),c(r,r)
        strict=neg(neg(minus(bound,witness)))
        value=c(predicate,p(witness,param))
        if arbitrary_index=='forall':
            universal=neg(sm(z,neg(predicate)))
            q=c(universal,p(bound,param))
            expected={'arbitrary_forall_elimination':eq(minus(band(strict,q),value),z)}
        else:
            assert arbitrary_index=='exists'
            existential=neg(neg(sm(z,predicate)))
            q=c(existential,p(bound,param))
            three=c(s,c(s,one))
            example=neg(neg(c(sm(z,predicate),p(three,z))))
            expected={'arbitrary_exists_introduction':eq(minus(band(strict,value),q),z),
                'nonboundary_existential_witness':eq(example,one)}
    if induction_calibration:
        neg=lambda a:c(nt,a)
        minus=lambda a,b:c(sub,p(a,b))
        band=lambda a,b:minus(a,neg(b))
        implies=lambda a,b:neg(minus(a,b))
        def formula(raw):
            pred=neg(raw);initial=c(c(pred,base),r)
            transition=implies(pred,c(pred,step))
            every=neg(sm(z,neg(transition)))
            return implies(band(initial,every),pred)
        raw=n('parameter','induction_predicate_body')
        below=neg(neg(minus(r,l)))
        quantified_raw=sm(z,neg(below))
        pred=neg(minus(l,r));p0=c(c(pred,base),r)
        down=band(c(pred,p(r,r)),neg(c(pred,p(c(s,r),r))))
        strict=neg(neg(minus(l,r)))
        failure=implies(band(p0,neg(pred)),band(strict,down))
        expected={'universal_bounded_induction_axiom':eq(formula(raw),one),
            'quantified_induction_instance':eq(formula(quantified_raw),one),
            'elementary_failure_witness_instance':eq(failure,one)}
    if witness:
        neg=lambda a:c(nt,a)
        minus=lambda a,b:c(sub,p(a,b))
        plus=lambda a,b:c(add,p(a,b))
        relation=lambda a,b:neg(plus(minus(a,b),minus(b,a)))
        if witness=='prerequisite':
            bit=neg(l);count,index=c(l,r),c(r,r)
            expected={'boolean_increment_guard':eq(minus(bit,relation(plus(count,bit),c(s,index))),minus(bit,relation(count,index)))}
        else:
            assert witness in ('invariant','selection','count-prefix','failure-value','decomposition','positive','predecessor-bound','downstep-true','downstep-false','downstep-full')
            raw=plus(minus(l,c(l,r)),minus(c(r,r),l)) if witness_instance else n('parameter','witness_predicate_body')
            predicate=neg(raw)
            bounded_all=neg(sm(z,neg(predicate)))
            count=sm(z,c(bounded_all,step))
            if witness=='invariant':expected={'all_prefix_count_invariant':eq(minus(bounded_all,relation(count,l)),z)}
            elif witness=='selection':
                product=lambda a,b:c(sm(z,r),p(a,b))
                select=lambda b,a,d:plus(product(b,a),product(neg(b),d))
                expected={'literal_count_selection':eq(select(bounded_all,count,l),l)}
            elif witness=='count-prefix':
                expected={'count_is_true_prefix':eq(c(bounded_all,p(count,r)),one)}
            elif witness=='failure-value':
                expected={'count_failure_value':eq(c(predicate,p(count,r)),c(bounded_all,step))}
            elif witness=='decomposition':
                complement=sm(z,neg(c(bounded_all,step)))
                expected={'count_complement_decomposition':eq(plus(count,complement),l)}
            elif witness=='positive':
                initial=c(predicate,p(z,r))
                conjunction=lambda a,b:minus(a,neg(b))
                goal=minus(conjunction(initial,neg(predicate)),neg(neg(count)))
                expected={'failed_induction_count_positive':eq(goal,z)}
            elif witness=='predecessor-bound':
                pred=minus(ident,one);w=c(pred,count)
                strict=neg(neg(minus(l,w)))
                expected={'positive_count_predecessor_bound':eq(minus(neg(neg(count)),strict),z)}
            else:
                pred=minus(ident,one);w=c(pred,count)
                at=lambda t:c(predicate,p(t,r))
                conjunction=lambda a,b:minus(a,neg(b))
                if witness=='downstep-true':goal=minus(neg(neg(count)),at(w))
                elif witness=='downstep-false':goal=minus(conjunction(neg(neg(count)),neg(at(count))),neg(at(c(s,w))))
                else:
                    strict=neg(neg(minus(l,w)))
                    failure=conjunction(at(z),neg(predicate))
                    conclusion=conjunction(strict,conjunction(at(w),neg(at(c(s,w)))))
                    goal=minus(failure,conclusion)
                expected={witness.replace('downstep-','predecessor_')+'_clause':eq(goal,z)}
    if division:
        neg=lambda a:c(nt,a)
        minus=lambda a,b:c(sub,p(a,b))
        plus=lambda a,b:c(add,p(a,b))
        if division=='order':
            a,bound,b=l,c(l,r),c(r,r)
            expected={'order_drop_addend':eq(minus(neg(minus(plus(a,b),bound)),neg(minus(a,bound))),z)}
        else:
            assert division in ('predicate','prefix','lower','upper','unit')
            product=lambda a,b:c(sm(z,r),p(a,b))
            raw=minus(product(c(s,l),c(r,r)),c(l,r))
            predicate=neg(raw)
            if division=='predicate':expected={'quotient_predicate_monotone':eq(minus(c(predicate,step),predicate),z)}
            elif division=='prefix':
                all_prefix=neg(sm(z,neg(predicate)))
                expected={'quotient_predicate_prefix':eq(c(all_prefix,step),predicate)}
            elif division=='lower':
                quotient=c(sm(z,predicate),p(l,ident))
                expected={'division_lower_bound':eq(neg(minus(product(quotient,r),l)),one),
                    'division_zero_numerator':eq(c(quotient,p(z,ident)),z)}
            elif division=='upper':
                quotient=c(sm(z,predicate),p(l,ident))
                upper=minus(neg(neg(r)),neg(neg(minus(product(c(s,quotient),r),l))))
                expected={'division_positive_upper_bound':eq(upper,z)}
            else:
                quotient=c(sm(z,predicate),p(l,ident))
                expected={'division_unit_divisor':eq(c(quotient,p(ident,one)),ident)}
    if quantifier_witness:
        assert quantifier_witness in ('forall','exists')
        neg=lambda a:c(nt,a)
        minus=lambda a,b:c(sub,p(a,b))
        band=lambda a,b:minus(a,neg(b))
        body=c(add,p(minus(l,c(l,r)),minus(c(r,r),l))) if witness_instance else n('parameter','bounded_predicate_body')
        predicate=neg(body)
        test=neg(predicate) if quantifier_witness=='exists' else predicate
        prefix=neg(sm(z,neg(test)))
        next_prefix=neg(sm(z,neg(prefix)))
        count=sm(z,c(next_prefix,step));index=minus(count,one)
        strict=neg(neg(minus(l,index)))
        value=c(predicate,p(index,r))
        if quantifier_witness=='exists':
            condition=neg(neg(sm(z,predicate)))
            goal=minus(condition,band(strict,value))
            expected={'bounded_existential_witness':eq(goal,z)}
        else:
            goal=minus(neg(prefix),band(strict,neg(value)))
            expected={'bounded_universal_counterexample':eq(goal,z)}
    if ea_order:
        neg=lambda a:c(nt,a)
        minus=lambda a,b:c(sub,p(a,b))
        plus=lambda a,b:c(add,p(a,b))
        band=lambda a,b:minus(a,neg(b))
        either=lambda a,b:neg(band(neg(a),neg(b)))
        relation=lambda a,b:neg(plus(minus(a,b),minus(b,a)))
        a,b=l,c(l,r);sb=c(s,b)
        old=neg(minus(a,sb));expanded=either(neg(minus(a,b)),relation(a,sb))
        strict=neg(neg(minus(sb,a)));weak=neg(minus(a,b))
        expected={
            'successor_not_zero':eq(relation(c(s,ident),z),z),
            'le_zero':eq(neg(minus(ident,z)),relation(ident,z)),
            'le_successor_forward':eq(minus(old,expanded),z),
            'le_successor_reverse':eq(minus(expanded,old),z),
            'strict_successor_le_forward':eq(minus(strict,weak),z),
            'strict_successor_le_reverse':eq(minus(weak,strict),z)}
    assert set(cert['conclusions'])==set(expected)
    for name,claim in cert['conclusions'].items():
        assert type(claim['line']) is int and 0<=claim['line']<len(values)
        assert values[claim['line']]==claim['formula']==expected[name]
    return {'nodes':original_node_count,'proof_lines':len(values),'used_schemas':sorted(used),
            'exact_endpoints':list(expected),'extra_axioms':[]}


def main():
    boolean='--boolean' in sys.argv
    induction='--induction' in sys.argv
    parameter='--parameter' in sys.argv
    subtraction='--subtraction' in sys.argv
    diagonal='recursion' if '--recursion' in sys.argv else 'decomposition' if '--decomposition' in sys.argv else '--diagonal' in sys.argv
    zero_congruence='--zero-congruence' in sys.argv
    transitivity='--transitivity' in sys.argv
    quotient='--quotient' in sys.argv
    subtraction_quotient='--quotient-subtraction' in sys.argv
    exponent_quotient='--quotient-exponent' in sys.argv
    sum_context='--quotient-sum-context' in sys.argv
    sum_bound='--quotient-sum-bound' in sys.argv
    quantifiers='--bounded-quantifiers' in sys.argv
    quantifier_transport='--bounded-quantifier-transport' in sys.argv
    offset='--quantifier-offset' in sys.argv
    arbitrary_index='exists' if '--arbitrary-exists' in sys.argv else 'forall' if '--arbitrary-forall' in sys.argv else False
    induction_calibration='--induction-calibration' in sys.argv
    witness='prerequisite' if '--witness-prerequisite' in sys.argv else 'invariant' if '--witness-invariant' in sys.argv else 'selection' if '--witness-selection' in sys.argv else 'count-prefix' if '--witness-count-prefix' in sys.argv else 'failure-value' if '--witness-failure-value' in sys.argv else False
    if '--witness-decomposition' in sys.argv:witness='decomposition'
    if '--witness-positive' in sys.argv:witness='positive'
    if '--witness-predecessor-bound' in sys.argv:witness='predecessor-bound'
    for name in ('true','false','full'):
        if '--downstep-'+name in sys.argv:witness='downstep-'+name
    division=False
    for name in ('order','predicate','prefix','lower','upper','unit'):
        if '--division-'+name in sys.argv:division=name
    quantifier_witness=False
    for name in ('forall','exists'):
        if '--quantifier-witness-'+name in sys.argv:quantifier_witness=name
    ea_order='--ea-order' in sys.argv
    prefix='sum-induction-calibration' if induction_calibration else 'sum-arbitrary-'+arbitrary_index if arbitrary_index else 'sum-quantifier-offset' if offset else 'sum-bounded-quantifier-transport' if quantifier_transport else 'sum-bounded-quantifiers' if quantifiers else 'sum-quotient-bound' if sum_bound else 'sum-quotient-context' if sum_context else 'sum-quotient-exponent' if exponent_quotient else 'sum-quotient-subtraction' if subtraction_quotient else 'sum-parameter-transport' if parameter else 'sum-quotient-arithmetic' if quotient else 'sum-equality-transitivity' if transitivity else 'sum-zero-congruence' if zero_congruence else 'sum-'+diagonal+'-fragments' if isinstance(diagonal,str) else 'sum-diagonal-fragments' if diagonal else 'sum-subtraction-fragments' if subtraction else 'sum-internal-induction' if induction else 'sum-boolean-fragments' if boolean else 'sum-fragments'
    here=Path(__file__).parent
    if witness:prefix='sum-witness-'+witness
    if isinstance(witness,str) and witness.startswith('downstep-'):prefix='sum-'+witness
    if division:prefix='sum-division-'+division
    if quantifier_witness:prefix='sum-quantifier-witness-'+quantifier_witness
    if ea_order:prefix='sum-ea-order'
    compressed=transitivity or quotient or subtraction_quotient or exponent_quotient or sum_context or sum_bound or quantifiers or quantifier_transport or offset or arbitrary_index or induction_calibration or witness or division or quantifier_witness or ea_order
    stored=(here/(prefix+('.json.gz' if compressed else '.json'))).read_bytes()
    raw=gzip.decompress(stored) if compressed else stored
    assert len(raw)<(24000000 if arbitrary_index else 16000000)
    cert=json.loads(raw)
    modes=(boolean,induction,parameter,subtraction,diagonal,zero_congruence,transitivity,quotient,subtraction_quotient,exponent_quotient,sum_context,sum_bound,quantifiers,quantifier_transport,offset,arbitrary_index,induction_calibration,witness)
    result=verify(cert,*modes,division=division,quantifier_witness=quantifier_witness,ea_order=ea_order)
    bad=copy.deepcopy(cert);bad['conclusions'][next(iter(bad['conclusions']))]['formula']=0
    try:verify(bad,*modes,division=division,quantifier_witness=quantifier_witness,ea_order=ea_order)
    except (AssertionError,KeyError):pass
    else:raise AssertionError('wrong endpoint accepted')
    bad=copy.deepcopy(cert);bad['proof'][0][1]=20
    try:verify(bad,*modes,division=division,quantifier_witness=quantifier_witness,ea_order=ea_order)
    except (AssertionError,KeyError):pass
    else:raise AssertionError('extra schema accepted')
    result.update(status='PASS_INDEPENDENT_FROZEN_SCHEMA_REPLAY',negative_controls=2,
                  certificate_bytes=len(raw),certificate_sha256=hashlib.sha256(raw).hexdigest(),
                  stored_bytes=len(stored),stored_sha256=hashlib.sha256(stored).hexdigest(),
                  full_EFA_reverse_proof=False)
    if arbitrary_index:
        # Independently show the strict-bound guard cannot be dropped. These
        # tiny standard counterexamples are controls, not proof premises.
        witness,bound,param=(1,0,0) if arbitrary_index=='forall' else (0,0,0)
        pred=lambda i:int(i+param==0)
        q=int(all(pred(i) for i in range(bound))) if arbitrary_index=='forall' else int(any(pred(i) for i in range(bound)))
        unguarded=max(q-pred(witness),0) if arbitrary_index=='forall' else max(pred(witness)-q,0)
        assert unguarded==1 and not witness<bound
        result['invalid_guard_control']={'dropped_strict_bound_has_counterexample':True,
            'witness':witness,'bound':bound,'parameter':param}
    (here/(prefix+'-replay.json')).write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result))

if __name__=='__main__':main()


