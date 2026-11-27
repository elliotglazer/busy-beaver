from pathlib import Path
import sys,json,itertools,hashlib
here=Path(__file__).resolve().parent;sys.path.insert(0,str(here.parent));from return_pop_probe import e
def read(p):
 return {(int(q),int(b)):(int(w),1 if d=="R" else -1,int(z)) for l in p.read_text().splitlines() for q,b,w,d,z in [l.split()]}
def replay(T,limit,target=None):
 q,h,t=74,0,set()
 for step in range(limit+1):
  if target is not None and (q,h,t)==target:return {"match":step}
  if step==limit or q==254:break
  b=int(h in t);w,d,q=T[q,b]
  if w:t.add(h)
  else:t.discard(h)
  h+=d
 return (q,h,t) if target is None else {"halt":step} if q==254 else {"no_match_through":limit}
orig=replay(e.T,58154)
boot={f:replay(read(here/f),120000,orig) for f in ("pa196-native-dup.tm","pa196-vac-choice.tm")}
# Finite Boolean test includes the case that numeric falsum has Boolean truth value 1.
imp=lambda a,b:(not a) or b
for e0,m,q,F in itertools.product([0,1],repeat=4):
 old=imp(imp(e0,imp(m,q)),F);ve=imp(imp(e0,q),F);vm=imp(imp(m,q),F)
 assert old==(ve and vm)
print(boot)
choice=json.loads((here/"pa196-vac-choice.json").read_bytes())["cheapest"]
out={"target":184,"qualified_best":196,"old_states":196,"old_source":3812,"native_dup":json.loads((here/"pa196-native-dup.json").read_bytes())["best"],"choice":{"source":choice["leaf_occurrences"],"states":choice["states"],"source_sha256":choice["source_sha256"],"table_sha256":choice["table_sha256"],"primitive_status":choice["primitive"]["status"],"first_failure_pc":choice["primitive"]["failures"][0]["site"]},"sender_AB_boolean_cases":16,"blank_reference_time":58154,"blank":boot}
(here/"PA184-RECEIPT.json").write_text(json.dumps(out,indent=2)+'\n')
