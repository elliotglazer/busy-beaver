"""Symbolic constructor costs only. No giant ground numerals are evaluated."""
from collections import Counter
from itertools import permutations
from pathlib import Path
import json
import qra_presentation as A


def rules_with(k,e):
    return A.axioms[:-1]+[('parameterized_K',k,e)]

def count(rules):
    all_terms=[t for _,l,r in rules for t in (l,r)]
    occurrences=[s for t in all_terms for s in A.subterms(t)]
    unique=set(occurrences)
    result={}
    for key,ts in [('expanded',occurrences),('shared',unique)]:
        ops=Counter(t[0] for t in ts if t[0]!='atom')
        best=min((sum((4+tag)*ops[op] for op,tag in zip(('plus','neg','seq','conv'),tags)),tags)
                 for tags in permutations(range(4)))
        result[key]={'operators':dict(ops),'constructor_calls':sum(ops.values()),
          'cantor_pair_calls':ops['plus']+ops['seq'],
          'double_operations':2*sum(ops.values()),
          'tag_successors_original':sum(ops[op]*(4+tag) for op,tag in zip(('plus','neg','seq','conv'),range(4))),
          'tag_successors_best':best[0],
          'best_tags':dict(zip(('plus','neg','seq','conv'),best[1]))}
    return result

# The p0 composition already imposes its own domain restriction.
d1=A.dom(A.p1)
e1=A.seq(A.seq(A.seq(d1,A.p0),A.conv(A.p0)),d1)
m1=A.meet(e1,A.seq(A.seq(A.p1,A.m),A.conv(A.p1)))
r1=A.meet(e1,A.seq(A.r,A.conv(A.p1)))
k1=A.seed_relation(r1,m1,e1)

if __name__=='__main__':
    result={'scope':'Symbolic constructor arithmetic. Not macro primitives, emitter DAGs or states.',
      'term_grammar':'I=0,m=1,p0=2,p1=3; for n>=4 tag=(n-4)%4, payload=(n-4)//4; plus/seq unpair payload, neg/conv use payload directly',
      'grammar_is_total_on_naturals':True,
      'search_target':'I rewrites to m, term codes 0 to 1',
      'unbounded_step_parameters':['a','b','c','context'],
      'finite_step_parameters':{'axiom':15,'orientation':2},
      'context_frames':6,
      'original':count(A.axioms),'drop_redundant_p0_domain':count(rules_with(k1,e1)),
      'physical_state_estimate':None}
    Path(__file__).with_name('equational-search-cost.json').write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
    print(json.dumps(result))
