from pathlib import Path
import sys,itertools,json,hashlib
from functools import lru_cache
here=Path(__file__).resolve().parent
from pa196_dup import e,sp,test_macro,compile_source,encode,verify
s=e.s;N=e.N;atoms=tuple(N["node"+str(i)] for i in (41,39,16,46,39,16))
@lru_cache(None)
def layouts(v):
 if len(v)==1:return [v[0]]
 return [(a,b) for i in range(1,len(v)) for a in layouts(v[:i]) for b in layouts(v[i:])]
records=[];best=None
for i,t in enumerate(layouts(atoms)):
 test_macro(t)
 for key,spans in [("eq",[(2340,2422)]),("mem",[(2584,2664)]),("both",[(2340,2422),(2584,2664)])]:
  try:
   new=sp.apply_closed_splices(e.tree,{rg:t for rg in spans});rows=sp.sites(new)
   assert sp.cfg_intervals(rows)==sp.cfg_arithmetic(rows)
   m=sp.metrics(new)
   if m['maximum_zero_run']>6:continue
   T=compile_source(new)
   score=len(T)//2
   records.append([score,key,i,len(rows),m['dag_nodes'],m['maximum_zero_run']])
   if best is None or score<best[0]:best=score,new,T,records[-1]
  except ValueError:pass
print("accepted",len(records),"best",min(records)if records else None,flush=True)
if best:
 score,new,T,rec=best; rows=sp.sites(new)
 (here/"pa196-native-dup.tm").write_bytes(encode(T));(here/"pa196-native-dup.sites.json").write_bytes(sp.compact(rows))
 for full in [True]:
  chk=verify(T,rows);print(chk,flush=True)
 (here/"pa196-native-dup.json").write_text(json.dumps({"best":rec,"all":records,"verification":chk,"macro_leaves":sp.size(t),"sha256":hashlib.sha256(encode(T)).hexdigest()},indent=2))
