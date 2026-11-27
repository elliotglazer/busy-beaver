"""NF197-style semantic edit: delete the ZF207 MP/AX return at source4328.
Candidate only. This changes the command semantics and needs a new proof-word
translation, plus whole primitive and startup certificates.
"""
from pathlib import Path
import json,hashlib
R=Path(__file__).resolve().parent
ns={'__file__':str(R/'source_rotations.py')}
exec(compile((R/'source_rotations.py').read_text().split('parents=defaultdict(list)')[0],'setup','exec'),ns)
base,s,tree,groups,at=[ns[x]for x in('base','s','tree','groups','at')]
old=s.sites(tree);assert old[4328]==['101011','CC',3]
removed=at['10101'];child=at['101010'];assert removed==17 and child==83
assert base[removed,0]==(0,1,child)
incoming=[k for k,v in base.items()if v[2]==removed]
assert incoming==[(11,1)],incoming
T={k:(w,d,child if t==removed else t)for k,(w,d,t)in base.items()if k[0]!=removed}
rows=[]
for p,op,arg in old:
 if p=='101011':continue
 if p.startswith('101010'):p='10101'+p[6:]
 rows.append([p,op,arg])
new=s.tree(rows);assert len(rows)==4340
assert s.graph_arithmetic(rows)[0]==s.graph_intervals(rows)
states=sorted({q for q,b in T});assert len(states)==206
names={q:i for i,q in enumerate(states)};names[209]=206
tp=R/'mp-fallthrough206.tm';fp=R/'mp-fallthrough206.sites.json'
tp.write_text(''.join(f'{names[q]} {b} {w} {"R"if d==1 else"L"} {names[t]}\n'for(q,b),(w,d,t)in sorted(T.items())))
fp.write_bytes(s.compact(rows))
report={'status':'UNACCEPTED_SEMANTIC_CANDIDATE','working_states':206,'rows':len(T),'source_instructions':len(rows),'removed_native_state':removed,'bypass_target_native':child,'redirected_incoming_rows':incoming,'deleted_source_ordinal':4328,'deleted_source_path':'101011','deleted_source_instruction':['CC',3],'native_to_dense':names,'table_sha256':hashlib.sha256(tp.read_bytes()).hexdigest(),'source_sha256':hashlib.sha256(fp.read_bytes()).hexdigest(),'source_metrics':s.metrics(new),'full_runtime':'pending','blank_startup':'pending','command_semantics':'pending','proof_word_translation':'pending'}
(R/'mp-fallthrough206-receipt.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps({k:v for k,v in report.items()if k!='native_to_dense'}))
