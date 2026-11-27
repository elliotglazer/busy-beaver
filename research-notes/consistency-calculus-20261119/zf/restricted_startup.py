"""Finite blank-start comparison and canonical frame check for the 206 fold."""
from pathlib import Path
import json,hashlib
R=Path(__file__).resolve().parent
ns={"__file__":str(R/"source_restricted_fold.py")};exec(compile((R/'source_restricted_fold.py').read_text(),str(R/'source_restricted_fold.py'),'exec'),ns)
base=ns['base'];paths=ns['paths'];names={int(k):v for k,v in json.loads((R/'contextual-fold-receipt.json').read_text())['native_to_dense'].items()};inverse={v:k for k,v in names.items()};candidate={(inverse[q],b):(w,d,inverse[t])for(q,b),(w,d,t)in ns['read'](R/'contextual206.tm').items()}
def step(tab,q,h,tape):
 b=int(h in tape);w,d,q=tab[q,b]
 if w:tape.add(h)
 else:tape.discard(h)
 return q,h+d
q=h=0;tape=set();startup_used=set();entries=[]
for n in range(58616):
 startup_used.add((q,int(h in tape)))
 if q==74:entries.append((n,h,sorted(i-h for i in tape)))
 q,h=step(base,q,h,tape)
reference=(q,h,set(tape));p=paths[25][0]
# Construct expected first source frame; unary register file is read from old runtime separately.
assert q==74,(q,h)
assert all(int(h+i in tape)==int(b)for i,b in enumerate(p))
assert h-1 in tape and all(h+i not in tape for i in range(len(p),48))and h+48 in tape
q=h=0;tape=set();matched=None;candidate_used=set()
for n in range(100001):
 if(q,h,tape)==reference:matched=n;break
 if q==209:break
 candidate_used.add((q,int(h in tape)));q,h=step(candidate,q,h,tape)
result={'baseline_startup_steps':58616,'candidate_startup_steps':matched,'exact_full_configuration_match':matched is not None,'baseline_entry_count_before_endpoint':len(entries),'baseline_startup_rows_13_37':sorted(x for x in startup_used if x[0]in(13,37)),'candidate_startup_rows_13_37':sorted(x for x in candidate_used if x[0]in(13,37)),'first_source_pc':25,'first_source_path':p,'reference_state':reference[0],'reference_head':reference[1],'reference_ones':len(reference[2]),'reference_tape_sha256':hashlib.sha256(json.dumps(sorted(reference[2])).encode()).hexdigest(),'entry_snapshot_count':len(entries)}
(R/'contextual-startup.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result))
assert matched is not None


