"""Bounded independent regression checks for proposed signed K constructor laws.
The accompanying note supplies the uniform argument; tests are not calibration.
"""
from functools import lru_cache
from math import isqrt
from pathlib import Path
import json
HERE=Path(__file__).resolve().parent
pair=lambda a,b:(a+b)*(a+b+1)//2+b
def unpair(p):
 s=(isqrt(8*p+1)-1)//2;b=p-s*(s+1)//2;return s-b,b
N=lambda a:a^1
I=lambda a,b:N(a) if b==1 else 8*pair(a,b)+6
Q=lambda i,a:8*pair(i,a)+2
R=lambda a,b:8*pair(a,b)+1
E=lambda a,b:8*pair(a,b)+4
pad=lambda a:I(6,a)
@lru_cache(None)
def labels(n):
 r=n%8;a,b=unpair(n//8)
 if r in (0,1,4,5):return frozenset((a,b))
 if r in (2,3):return frozenset((a,))|labels(b)
 return labels(a)|labels(b)
@lru_cache(None)
def val(n,env,mode):
 r=n%8;a,b=unpair(n//8);x=(env>>a)&1;y=(env>>b)&1
 if r in (0,1):
  atom=(x<y) if mode==0 else (x!=y) if mode==1 else True
  return atom if r==1 else not atom
 if r in (4,5):return (x==y) if r==4 else (x!=y)
 if r in (2,3):
  z=val(b,env&~(1<<a),mode) and val(b,env|(1<<a),mode)
  return z if r==2 else not z
 z=(not val(a,env,mode)) or val(b,env,mode)
 return z if r==6 else not z
assert labels(0)=={0}
assert all(all(v<n for v in labels(n)) for n in range(1,4096))
assert all(pad(n)>n and pad(n)>1 for n in range(4096))
checks=0
for mode in (0,1):
 for env in (0,1,2,3,5,10):
  for n in range(512):
   assert val(N(n),env,mode)==(not val(n,env,mode));checks+=1
  for a in range(32):
   for b in range(32):
    assert val(I(a,b),env,mode)==((not val(a,env,mode)) or val(b,env,mode));checks+=1
assert val(1,0,2) and not val(I(1,1),0,2)
assert I(3,1)<3 and I(1,1)<1 and I(0,0)==6
assert I(6,1)==7 and I(6,0)==174
# A raw positive implication with consequent1 is noncanonical.
raw=8*pair(2,1)+6
assert raw==62 and I(2,1)==3
result={'status':'PASS_BOUNDED_CONSTRUCTOR_REGRESSIONS','semantic_checks':checks,
 'positive_label_bound_checked_through':4095,'zero_label_exception':list(labels(0)),
 'padding_checked_through':4095,'reflexive_R_counterexample':{'F_value':True,'I_F_F_code':I(1,1),'I_F_F_value':False},
 'failed_old_dominance_examples':[[3,1,I(3,1)],[1,1,I(1,1)]],
 'failed_old_zero_alias':{'new_I_0_0':I(0,0),'old_I_0_0':0},
 'noncanonical_raw_implication':{'raw_code':raw,'decoded_children':[2,1],'canonical_I':I(2,1)},
 'scope':'Bounded regression checks and concrete counterexamples, not a proof of global calibration or source/runtime correctness.'}
(HERE/'signed-k-conditions-result.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result,indent=2))
