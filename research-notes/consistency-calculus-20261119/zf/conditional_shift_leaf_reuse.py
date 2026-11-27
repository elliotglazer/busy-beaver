"""Three finite address-sensitive donor trials for the new conditional tail.

Each trial preserves the source and changes one or two generic H leaves
to the existing native43 leaf. Full replay, not source similarity, decides
whether its suffix-sensitive optimization is applicable.
"""
from pathlib import Path
import json,hashlib
R=Path(__file__).resolve().parent
original='conditional-shift-weak-before-clear-210'
receipt=json.loads((R/(original+'-receipt.json')).read_text())
inv={v:int(k)for k,v in receipt['native_to_dense'].items()}
base={(inv[int(q)],int(b)):(int(w),d,inv[int(t)])for q,b,w,d,t in(l.split()for l in(R/(original+'.tm')).read_text().splitlines())}
for label,replaces in [('inc',{211:43}),('dec',{210:43}),('both',{210:43,211:43})]:
 T={k:(w,d,replaces.get(t,t))for k,(w,d,t)in base.items()if k[0]not in replaces}
 seen=set();todo=[0]
 while todo:
  q=todo.pop()
  if q==209 or q in seen:continue
  seen.add(q);todo.extend(T[q,b][2]for b in(0,1))
 names={q:i for i,q in enumerate(sorted(seen))};names[209]=len(seen)
 stem='conditional-shift-reuse-'+label+'-'+str(len(seen))
 table=R/(stem+'.tm');source=R/(stem+'.sites.json')
 table.write_text(''.join(f'{names[q]} {b} {w} {d} {names[t]}\n'for(q,b),(w,d,t)in sorted(T.items())if q in seen))
 source.write_bytes((R/(original+'.sites.json')).read_bytes())
 out={**receipt,'stem':stem,'status':'LITERAL_DONOR_TRIAL_UNVERIFIED','native_to_dense':names,'working_states':len(seen),'donor_trial':replaces,'table_sha256':hashlib.sha256(table.read_bytes()).hexdigest(),'source_sha256':hashlib.sha256(source.read_bytes()).hexdigest()}
 (R/(stem+'-receipt.json')).write_text(json.dumps(out,indent=2)+'\n')
 print(stem)
