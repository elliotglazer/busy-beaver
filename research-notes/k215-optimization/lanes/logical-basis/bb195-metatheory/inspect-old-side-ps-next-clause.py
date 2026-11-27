"""Read-only old-side PS clause decomposition; no native proof generation/replay."""
from pathlib import Path
import hashlib,json,time
from datetime import datetime,timezone
from collections import Counter
from functools import lru_cache
OWN=Path(__file__).resolve().parent
seed=OWN/'build-native-old-side-ps-gamma4-forward.py'
PIN='142bc9d9355aefd3f6e1131c7b9adaefb9232ba3aa9808b6ff3355af7a4469f6'
assert hashlib.sha256(seed.read_bytes()).hexdigest()==PIN
scope={'__file__':str(seed)}
exec(compile(seed.read_text(encoding='utf-8-sig').split('\nstart=time.monotonic();steps.clear()')[0],str(seed),'exec'),scope)
parse,subst,fv=scope['parse'],scope['subst'],scope['fv']
sp,w=scope['sp'],scope['w']
start=time.monotonic();reports=[]
for index,(sid,tid) in enumerate(zip(scope['sclauses'],scope['tclauses'])):
 A=parse(sp,sid);B=parse(w,tid);counts=Counter();events=[]
 @lru_cache(None)
 def visit(a,b):
  assert time.monotonic()-start<25
  assert fv(a)==fv(b)
  if a==b:counts['identity']+=1;return
  assert a[0]==b[0],('shape',a[0],b[0])
  if a[0]=='I':
   counts['implication']+=1;visit(b[1],a[1]);visit(a[2],b[2]);return
  assert a[0]=='Q',('nonquantifier',a,b)
  x,c=a[1:];y,d=b[1:]
  if x==y:counts['same_binder']+=1;visit(c,d);return
  assert y not in fv(c)-{x}
  counts['changed_binder']+=1;events.append({'source_binder':x,'target_binder':y,'body_free':sorted(fv(c))})
  visit(subst(c,x,y),d)
 visit(A,B)
 reports.append({'index':index,'source_clause':sid,'target_clause':tid,'free':sorted(fv(A)),'comparison_counts':dict(counts),'changed_binders':events})
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'SOURCE_DECOMPOSITION_ONLY_NO_PROOF','producer_intake_sha256':PIN,'source_specialization_sha256':scope['SP'],'C1_witness_sha256':scope['WP'],'source_PS':1071,'target_PS':7436,'source_P0':1065,'target_P0':7385,'clauses':reports,'seconds':time.monotonic()-start}
raw=(json.dumps(report,indent=2)+'\n').encode()
with (OWN/'old-side-ps-next-clause-source-inspection.json').open('xb') as f:f.write(raw)
print(json.dumps({'sha256':hashlib.sha256(raw).hexdigest(),'seconds':report['seconds'],'clauses':reports},indent=2))
