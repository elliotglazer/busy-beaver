"""Literal check of a six-valued obstruction to eliminating QI by vacuity alone."""
import json
from pathlib import Path
# Upsets of {0<1} plus isolated point 2, as bit masks.
U=(0,2,3,4,6,7); n=6; top=5
# Literal implication table independently copied from the discovered algebra.
I=((5,5,5,5,5,5),(3,5,5,3,5,5),(3,4,5,3,4,5),
   (2,2,2,5,5,5),(0,2,2,3,5,5),(0,1,2,3,4,5))
q=(0,0,1,3,3,5)
N=tuple(I[a][0] for a in range(n))
le=lambda a,b: U[a]&~U[b]==0
# Validate the implication adjunction to intersection, not only the sample laws.
for a in range(n):
 for b in range(n):
  for c in range(n):
   assert le(c,I[a][b]) == (U[a]&U[c]&~U[b]==0)
assert q[0]==0 and q[top]==top
for a in range(n):
 assert le(N[q[N[q[a]]]],a)  # Ex Q a -> a (B6)
 for b in range(n):
  assert le(q[I[a][b]],I[q[a]][q[b]])  # modal normality
regular=[a for a in range(n) if N[N[a]]==a]
assert regular==[0,2,3,5]
for a in regular:
 assert N[N[I[a][q[a]]]]==top
assert q[2]==1 and N[N[q[2]]]==2 and not le(2,1)
assert not le(q[2],q[q[2]])
result={'status':'PASS_MODAL_OBSTRUCTION','upsets':U,'implication':I,'box':q,
        'regular_values':regular,'validated':['Heyting adjunction','closed-GEN preservation','normality','seriality','B6','NN atomic persistence for every regular value'],
        'failures':{'QS_input':2,'QI_input':2},
        'scope':'No membership/equality operations or literal K seed model supplied. Refutes a derivation from modal rows plus projected atomic persistence alone.'}
Path(__file__).with_name('modal-obstruction-certificate.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({k:result[k] for k in ('status','box','regular_values','failures','scope')}))
