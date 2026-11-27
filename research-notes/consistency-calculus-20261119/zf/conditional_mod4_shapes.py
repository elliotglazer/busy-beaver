"""Bounded seven-instruction mod4 observers preserving six-zero decoding."""
from pathlib import Path
from functools import lru_cache
from itertools import permutations
import json,time
R=Path(__file__).resolve().parent
n={'__file__':str(R/'conditional_shift_compile.py')}
exec(compile((R/'conditional_shift_compile.py').read_text().split('variants=[]')[0],'setup','exec'),n)
s=n['s']
@lru_cache(None)
def shapes(lo,hi):
 if hi-lo==1:return(lo,)
 return tuple((a,b)for mid in range(lo+1,hi)for a in shapes(lo,mid)for b in shapes(mid,hi))
def put(t,leaves):
 return leaves[t]if type(t)is int else(put(t[0],leaves),put(t[1],leaves))
out=[];tested=0;start=time.monotonic();timed_out=False
orders=sorted(set(permutations('dddcbh')))
for order in orders:
 if time.monotonic()-start>25:timed_out=True;break
 for cc in range(1,6):
  for cb in range(1,5):
   mapping={'d':('CD',5),'c':('CC',cc),'b':('CB',cb),'h':('CH',None)}
   leaves=[('CD',5)]+[mapping[x]for x in order]
   for shape in shapes(0,7):
    guard=put(shape,leaves)
    if s.boundary(guard)!=(0,0,True)or s.sites(guard)[0][0]!='0000':continue
    rows=s.sites((guard,('CI',7)));g=s.graph_intervals(rows)
    assert g==s.graph_arithmetic(rows)[0]
    tested+=1;good=True
    for h in range(33):
     value=h;pc=0
     for tick in range(150):
      p,op,a=rows[pc]
      if op in('CH','CI'):
       good=(op=='CH')==(h%4==1)and value==0;break
      if op=='CD':
       zero=value==0
       if not zero:value-=1
       pc=g[pc][1][0 if zero else 1]
      else:pc=g[pc][1][0]
     else:good=False
     if not good:break
    if good:out.append({'tree':guard,'rows':s.sites(guard),'continue':cc,'break':cb})
report={'tested_closed_shapes':tested,'survivors':out,'first_global_address':'000000','inputs_per_shape':33,'timed_out':timed_out,'seconds':time.monotonic()-start}
(R/'conditional-mod4-shapes.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({'tested':tested,'survivors':len(out),'rows':[v['rows']for v in out]},indent=2))
