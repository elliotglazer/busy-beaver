"""Explicit bounded-SUM first-downstep witness; tests are not a formal proof."""
from pathlib import Path
from functools import lru_cache
from itertools import product
import json,hashlib
from sum_symbolic import System
from efa_sum import pair,unpair


def expression():
    p=System();r=p.a.put('parameter','predicate_body')
    one=p.C(p.S,p.Z);nt=p.C(p.SUB,p.P(one,p.I))
    pred=p.C(p.SUB,p.P(p.I,one))
    predicate=p.C(nt,r)
    prefix=p.C(nt,p.SUM(p.Z,p.C(nt,predicate)))
    count=p.SUM(p.Z,p.C(prefix,p.T))
    witness=p.C(pred,count)
    return p,r,predicate,prefix,count,witness


def main():
    p,r,predicate,prefix,count,witness=expression()
    cases=failures=0;max_bound=11
    for n in range(max_bound+1):
        for bits in product(range(2),repeat=n+1):
            @lru_cache(maxsize=20000)
            def ev(t,x):
                op,*args=p.a.nodes[t]
                if op=='Z':return 0
                if op=='S':return x+1
                if op in ('L','R'):return unpair(x)[0 if op=='L' else 1]
                if op=='ADD':a,b=unpair(x);return a+b
                if op=='SUB':a,b=unpair(x);return max(a-b,0)
                if op=='parameter':
                    index,_=unpair(x);assert index<=n
                    return 1-bits[index]
                if op=='C':return ev(args[0],ev(args[1],x))
                if op=='P':return pair(ev(args[0],x),ev(args[1],x))
                assert op=='SUM'
                bound,param=unpair(x);assert bound<=max_bound+1
                return ev(args[0],param)+sum(ev(args[1],pair(i,param)) for i in range(bound))
            argument=pair(n,0)
            c,w=ev(count,argument),ev(witness,argument)
            assert 0<=c<=n and 0<=w<=n
            expected=next((i for i in range(n) if not bits[i]),n)
            assert c==expected
            if bits[0] and not bits[n]:
                failures+=1
                assert w<n and bits[w]==1 and bits[w+1]==0
            cases+=1
    cert={'format':'efa-sum-elementary-expression-v1','nodes':p.a.nodes,
        'predicate_body':r,'predicate':predicate,'all_prefix':prefix,
        'first_failure_count':count,'preceding_downstep_witness':witness,
        'definitions':{'prefix':'A(k,x)=N(sum_{j<k}N(P(j,x)))',
            'count':'C(n,x)=sum_{i<n}A(i+1,x)','witness':'w(n,x)=pred(C(n,x))'},
        'constructors':['C','P','SUM'],'unrestricted_recursion':False,
        'uniform_frozen20_correctness_certificate':False}
    raw=(json.dumps(cert,separators=(',',':'))+'\n').encode('ascii')
    here=Path(__file__).parent
    (here/'elementary-induction-witness-expression.json').write_bytes(raw)
    result={'status':'PASS_BOUNDED_EXPRESSION_TESTS_NOT_FORMAL_PROOF','cases':cases,
        'induction_failure_cases':failures,'maximum_bound':max_bound,
        'term_nodes':len(p.a.nodes),'expression_bytes':len(raw),
        'expression_sha256':hashlib.sha256(raw).hexdigest(),
        'uniform_elementary_definition':True,'formal_correctness_proved':False}
    (here/'elementary-induction-witness-test.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result))

if __name__=='__main__':main()
