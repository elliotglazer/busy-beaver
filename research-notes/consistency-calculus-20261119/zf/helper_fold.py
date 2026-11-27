"""Synthesize a helper-routed merged row, beyond selecting either original row.
All canonical, startup and symbolic-interior finite decoder contexts are tested.
Any output still requires exact startup and whole primitive validation.
"""
from pathlib import Path
from collections import defaultdict
import json,time,hashlib
R=Path(__file__).resolve().parent
wrapper={'__file__':str(R/'complete_contexts.py')}
exec(compile((R/'complete_contexts.py').read_text(),'contexts','exec'),wrapper)
ns=wrapper['ns'];base,cases,region=ns['base'],ns['cases'],ns['region'];ENTRY=74
hits=defaultdict(set)
for i,(ini,eq,eh,out,*_)in enumerate(cases):
 q=ENTRY;h=0;tape=ini.copy()
 for _ in range(100):
  hits[q].add(i);w,d,q=base[q,tape[h]];tape[h]=w;h+=d
  if q not in region:break
pairs=[]
for q in sorted(region-{ENTRY}):
 for p in sorted(region-{ENTRY,q}):
  if p>=q:continue
  for free in(0,1):
   common=1-free
   if base[q,common]!=base[p,common]:continue
   if base[q,free]==base[p,free]:continue
   # Prefer low-cost subtrees and the previously near-successful 102/55 pair.
   affected=sorted(hits[q]|hits[p]);pairs.append((0 if(q,p)==(102,55)else 1,len(affected),q,p,free,affected))
pairs.sort();started=time.monotonic();trials=0;found=[];pairrecords=[]
for _,count,removed,retained,free,affected in pairs:
 failed_cases=[];passed_best=0;common=base[retained,1-free]
 original=[base[removed,free],base[retained,free]]
 actions=list(dict.fromkeys(original+[(w,d,t)for w in(0,1)for d in(-1,1)for t in sorted({q for q,b in base})]))
 for action in actions:
  rows={free:action,1-free:common};checked=0;bad=None
  # Replay remembered discriminators first, then every affected input.
  order=list(dict.fromkeys(failed_cases+affected))
  for i in order:
   ini,eq,eh,out,*_=cases[i];q=ENTRY;h=0;tape=ini.copy();failed=False
   for tick in range(160):
    if h not in tape or(q,tape[h])not in base:failed=True;break
    w,d,q=rows[tape[h]]if q==retained else base[q,tape[h]]
    if q==removed:q=retained
    tape[h]=w;h+=d
    if(q,h)==(eq,eh)and tape==out:break
   else:failed=True
   if failed:bad=i;break
   checked+=1
  trials+=1;passed_best=max(passed_best,checked)
  if bad is not None:
   if bad not in failed_cases:failed_cases.append(bad)
  else:
   T={(q,b):(w,d,retained if t==removed else t)for(q,b),(w,d,t)in base.items()if q!=removed}
   T[retained,free]=(action[0],action[1],retained if action[2]==removed else action[2])
   labels=sorted({q for q,b in T});names={q:i for i,q in enumerate(labels)};names[209]=len(labels)
   path=R/'helper206.tm';path.write_text(''.join(f'{names[q]} {b} {w} {"R"if d==1 else"L"} {names[t]}\n'for(q,b),(w,d,t)in sorted(T.items())))
   found.append({'remove':removed,'retain':retained,'free_bit':free,'action':action,'native_to_dense':names,'sha256':hashlib.sha256(path.read_bytes()).hexdigest(),'affected_cases':count});break
  if time.monotonic()-started>120:break
 pairrecords.append({'remove':removed,'retain':retained,'free_bit':free,'affected':count,'discriminator_cases':failed_cases,'best_passed':passed_best})
 if found or time.monotonic()-started>120:break
report={'status':'CANDIDATE_REQUIRES_WHOLE_RUNTIME'if found else'NO_CANDIDATE','pairs_available':len(pairs),'pairs_checked':len(pairrecords),'trials':trials,'seconds':time.monotonic()-started,'found':found,'records':pairrecords}
(R/'helper-fold-receipt.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({k:v for k,v in report.items()if k!='records'}))
