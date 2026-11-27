"""Complete finite decoder contexts including every symbolic interior return."""
from pathlib import Path
import json
R=Path(__file__).resolve().parent
ns={'__file__':str(R/'source_restricted_fold.py')};exec(compile((R/'source_restricted_fold.py').read_text().split('trials=[];folds=[];start=time.monotonic()')[0],'source','exec'),ns)
base,cases,region=ns['base'],ns['cases'],ns['region'];seen={};fail=[]
for entry in json.loads((R/'baseline-interior-entries.json').read_text()):
 q,onl,L,S=entry['state'];assert not onl
 def prefix(segs,limit):
  out=[]
  for seg in segs:
   if seg[0]=='b':out.append(seg[1])
   elif seg[0]=='r':
    out.extend([seg[1]]*min(seg[3],limit-len(out)))
    if seg[2]and len(out)<limit:return out
   else:return out
   if len(out)>=limit:return out[:limit]
  return out
 assert prefix(L,1)==[1]
 xs=prefix(S,40);key=tuple(xs)
 if key in seen:continue
 ini={-1:1,**dict(enumerate(xs))};tape=ini.copy();q=74;h=0
 for n in range(1,101):
  assert h in tape,('unfixed',entry['site'],q,h,len(xs))
  w,d,q=base[q,tape[h]];tape[h]=w;h+=d
  if q not in region:break
 else:raise ValueError('timeout')
 seen[key]=(ini,q,h,tape,'interior-'+str(entry['site']),'interior',n)
cases.extend(seen.values())
ns['cases']=cases
print(json.dumps({'complete_cases':len(cases),'distinct_interior_prefixes':len(seen),'min_fixed_prefix':min(len(p)for p in seen)}))
