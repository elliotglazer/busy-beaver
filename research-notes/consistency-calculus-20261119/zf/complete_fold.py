"""Bounded contextual state-fold search using complete source and startup frames."""
from pathlib import Path
import json,time,hashlib
R=Path(__file__).resolve().parent;wrapper={'__file__':str(R/'complete_contexts.py')};exec(compile((R/'complete_contexts.py').read_text(),'contexts','exec'),wrapper);ns=wrapper['ns']
base=ns['base'];cases=ns['cases'];region=ns['region'];ENTRY=74
hit={q:[]for q in region}
for i,(ini,eq,eh,out,*_)in enumerate(cases):
 q=ENTRY;h=0;tape=ini.copy();seen=set()
 for _ in range(100):
  seen.add(q);w,d,q=base[q,tape[h]];tape[h]=w;h+=d
  if q not in region:break
 for q in seen:hit[q].append(i)
started=time.monotonic();trials=0;best=[];largest=0
for removed in sorted(region-{ENTRY},key=lambda q:len(hit[q])):
 for retained in sorted(region-{ENTRY,removed}):
  for rowmask in (0,1,2,3):
   # Each merged row comes from one of the states; execution may stutter.
   rows={b:base[(removed if rowmask&(1<<b)else retained),b]for b in(0,1)}
   affected=set(hit[removed])
   if rowmask:affected.update(hit[retained])
   checked=0;failed=False
   for i in sorted(affected):
    ini,eq,eh,out,*_=cases[i];q=ENTRY;h=0;tape=ini.copy()
    for _ in range(120):
     if h not in tape or(q,tape[h])not in base:failed=True;break
     w,d,q=(rows[tape[h]]if q==retained else base[q,tape[h]])
     if q==removed:q=retained
     tape[h]=w;h+=d
     if(q,h)==(eq,eh)and tape==out:break
    else:failed=True
    if failed:break
    checked+=1
   trials+=1;largest=max(largest,checked)
   if not failed:
    tab={(s,b):(w,d,retained if t==removed else t)for(s,b),(w,d,t)in base.items()if s!=removed}
    for b,(w,d,t)in rows.items():tab[retained,b]=(w,d,retained if t==removed else t)
    assert ns['check'](tab)[0]
    best.append((removed,retained,rowmask,tab));break
   if time.monotonic()-started>120:break
  if best or time.monotonic()-started>120:break
 if best or time.monotonic()-started>120:break
report={'trials':trials,'seconds':time.monotonic()-started,'max_affected_cases_passed':largest,'hits':{str(q):len(v)for q,v in hit.items()},'found':[(q,p,m)for q,p,m,t in best]}
if best:
 q,p,m,t=best[0];states=sorted({s for s,b in t});names={s:i for i,s in enumerate(states)};names[209]=len(states)
 target=R/'complete206.tm';target.write_text(''.join(f'{names[s]} {b} {w} {"R"if d==1 else"L"} {names[z]}\n'for(s,b),(w,d,z)in sorted(t.items())))
 report['sha256']=hashlib.sha256(target.read_bytes()).hexdigest();report['native_to_dense']=names
(R/'complete-fold-receipt.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps({k:v for k,v in report.items()if k!='hits'}))
