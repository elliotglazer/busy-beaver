"""Exhaustive tiny Heyting-algebra search for modal QS independence.
No set-theoretic model or full native-calculus consistency claim.
"""
from itertools import product
from pathlib import Path
import json,time
start=time.monotonic();results=[]
posets=[('chain3',3,[(0,1),(1,2),(0,2)]),('V3',3,[(0,1),(0,2)]),('Lambda3',3,[(0,2),(1,2)]),('edge3',3,[(0,1)]),('chain4',4,[(i,j) for i in range(4) for j in range(i+1,4)]),('V4',4,[(0,1),(0,2),(0,3)])]
for name,n,rel in posets:
 sets=[s for s in range(1<<n) if all(not(s>>a&1) or s>>b&1 for a,b in rel)]
 N=len(sets);idx={s:i for i,s in enumerate(sets)};top=N-1
 impl=[]
 for a in sets:
  row=[]
  for b in sets:
   allowed=((1<<n)-1)^a|b
   interior=0
   for s in sets:
    if s & ~allowed==0:interior|=s
   row.append(idx[interior])
  impl.append(row)
 neg=[impl[a][0] for a in range(N)]
 checked=0;admissible=0;bad=[];timeout=False
 for mid in product(range(N),repeat=N-2):
  if time.monotonic()-start>18:timeout=True;break
  q=(0,*mid,top);checked+=1
  # B6: not Box not Box A <= A.
  if any(sets[neg[q[neg[q[a]]]]] & ~sets[a] for a in range(N)):continue
  # Normal modal implication distribution.
  if any(sets[q[impl[a][b]]] & ~sets[impl[q[a]][q[b]]] for a in range(N) for b in range(N)):continue
  admissible+=1
  violations=[a for a in range(N) if sets[neg[neg[q[a]]]] & ~sets[q[a]]]
  if violations:
   bad.append({'q':q,'QS_counterinputs':violations,'QI_counterinputs':[a for a in range(N) if sets[q[a]] & ~sets[q[q[a]]]],'serial_witness_values':[a for a in range(N) if neg[q[neg[a]]]==top]})
   break
 results.append({'poset':name,'upsets':sets,'implication':impl,'negation':neg,'tested_functions':checked,'admissible_B6_serial_normal':admissible,'countermodels':bad,'exhausted':not timeout and not bad})
 if timeout:break
out={'scope':'Modal rows only. q(0)=0, q(1)=1, normality, B6. No K seed/equality/membership interpretation.','elapsed':time.monotonic()-start,'results':results}
Path(__file__).with_name('modal-heyting-results.json').write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps(out))
