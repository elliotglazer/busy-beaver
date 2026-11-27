"""Source-only bounded synthesis of a membership-residue observer.

Tests exact modulo-four behavior before any physical assembly. Uses the
source interpreter with two independent CFG resolvers.
"""
from pathlib import Path
import json
R=Path(__file__).resolve().parent
n={'__file__':str(R/'conditional_shift_compile.py')}
exec(compile((R/'conditional_shift_compile.py').read_text().split('variants=[]')[0],'setup','exec'),n)
s=n['s'];D=n['D'];C=n['C'];B=n['B'];I=n['I']
results=[]
for cc in range(1,6):
 for cb in range(1,5):
  guard=(D(5),((D(5),((D(5),(D(5),C(cc))),B(cb))),('CH',None)))
  test=(guard,I(7));rows=s.sites(test);g=s.graph_intervals(rows)
  if g!=s.graph_arithmetic(rows)[0]:raise AssertionError('CFG')
  outcomes=[]
  for h in range(33):
   value=h;pc=0
   for tick in range(200):
    p,op,a=rows[pc]
    if op=='CH':outcomes.append(('HALT',value));break
    if op=='CI':outcomes.append(('END',value));break
    if op=='CD':
     zero=value==0
     if not zero:value-=1
     pc=g[pc][1][0 if zero else 1]
    else:pc=g[pc][1][0]
   else:outcomes.append(('LOOP',value))
  if all(z[0]==('HALT'if h%4==1 else'END')and z[1]==0 for h,z in enumerate(outcomes)):
   results.append({'continue':cc,'break':cb,'tree':guard,'boundary':s.boundary(guard),'rows':s.sites(guard),'outcomes':outcomes})
out={'survivors':results,'families_tested':20,'inputs_per_family':33}
(R/'conditional-mod4-guard-source.json').write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps(out,indent=2))
