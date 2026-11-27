from itertools import product
from pathlib import Path
import json
checks=0; unsafe_bad=0
for edges in product((False,True),repeat=4):
 R=[[edges[2*i+j] for j in range(2)] for i in range(2)]
 def box(v):return [all(not R[i][j] or v[j] for j in range(2)) for i in range(2)]
 def neg(v):return [not x for x in v]
 def imp(v,w):return [not x or y for x,y in zip(v,w)]
 for P in product((False,True),repeat=2):
  for M in product((False,True),repeat=2):
   Q=neg(P)
   old=box(imp(Q,neg(box(imp(Q,neg(M))))))
   safe=box(imp(box(imp(M,P)),P))
   pulled=imp(box(imp(M,P)),box(P))
   assert old==safe
   checks+=2;unsafe_bad+=sum(x!=y for x,y in zip(old,pulled))
r={'safe_equivalence_world_checks':checks,'unrestricted_pulled_counterexamples':unsafe_bad,'explicit_symmetric_serial_counterexample':{'R':[[False,True],[True,False]],'P':[False,True],'M':[True,True],'at_world':1,'old_request':False,'safe_request':False,'pulled_request':True},'scope':'sanity check; mathematical equivalence follows propositional contraposition under boxes'}
Path(__file__).with_name('negative-request-sanity.json').write_text(json.dumps(r,indent=2)+'\n');print(json.dumps(r))
