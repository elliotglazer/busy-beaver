"""Change MP/AX return from CC3 to CB1. Counts do not establish correctness."""
from pathlib import Path
from collections import Counter
import json,hashlib
R=Path(__file__).resolve().parent
ns={'__file__':str(R/'source_rotations.py')}
exec(compile((R/'source_rotations.py').read_text().split('parents=defaultdict(list)')[0],'setup','exec'),ns)
base,s,groups=ns['base'],ns['s'],ns['groups'];rows=s.sites(ns['tree']);assert rows[4328]==['101011','CC',3]
rows[4328][1:]=['CB',1]
actions=Counter()
for q,gs in groups.items():
 for node in gs:
  if node[1]==('CB',1):actions[base[q,1]]+=1
print('actions',actions)
for i,(action,_)in enumerate(actions.most_common()):
 T=dict(base);T[17,1]=action
 states=sorted({q for q,b in T});names={q:i for i,q in enumerate(states)};names[209]=len(states)
 stem=f'nip-return207-{i}';tp=R/(stem+'.tm');sp=R/(stem+'.sites.json')
 tp.write_text(''.join(f'{names[q]} {b} {w} {"R"if d==1 else"L"} {names[t]}\n'for(q,b),(w,d,t)in sorted(T.items())));sp.write_bytes(s.compact(rows))
 report={'status':'UNACCEPTED_SEMANTIC_CANDIDATE','working_states':len(states),'changed_row':[17,1],'old_action':base[17,1],'new_action':action,'native_to_dense':names,'table_sha256':hashlib.sha256(tp.read_bytes()).hexdigest(),'source_sha256':hashlib.sha256(sp.read_bytes()).hexdigest()}
 (R/(stem+'-receipt.json')).write_text(json.dumps(report,indent=2)+'\n');print(stem,action)
