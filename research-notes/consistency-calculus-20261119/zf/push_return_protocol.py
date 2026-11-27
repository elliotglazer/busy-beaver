"""Preserve AX/MP outputs through fallthrough using the shared Push subtree.

Replace return CC3 with Push, then use the existing Shift tail. Explicit
Shift remains unchanged; successful AX/MP results survive in cache.
"""
from pathlib import Path
import json,hashlib
R=Path(__file__).resolve().parent
ns={'__file__':str(R/'source_rotations.py')}
exec(compile((R/'source_rotations.py').read_text().split('parents=defaultdict(list)')[0],'setup','exec'),ns)
s,tree,base,at=[ns[x]for x in('s','tree','base','at')]
push=s.subtree(tree,'1010101110');assert s.boundary(push)==(0,0,False)and len(s.sites(push))==19
assert at['1010101110']==18
new=s.replace(tree,'101011',push);rows=s.sites(new)
assert s.graph_intervals(rows)==s.graph_arithmetic(rows)[0]
T=dict(base);assert T[17,1]==(0,-1,94);T[17,1]=(1,1,18)
seen=set();todo=[0]
while todo:
 q=todo.pop()
 if q==209 or q in seen:continue
 seen.add(q);todo.extend(T[q,b][2]for b in(0,1))
labels=sorted(seen);names={q:i for i,q in enumerate(labels)};names[209]=len(labels)
stem='push-return'+str(len(labels));tp=R/(stem+'.tm');sp=R/(stem+'.sites.json')
tp.write_text(''.join(f'{names[q]} {b} {w} {"R"if d==1 else"L"} {names[t]}\n'for(q,b),(w,d,t)in sorted(T.items())if q in seen));sp.write_bytes(s.compact(rows))
record={'status':'UNACCEPTED_PUSH_RETURN_PROTOCOL','working_states':len(labels),'native_to_dense':names,'changed_rows':[[17,1,[0,-1,94],[1,1,18]]],'source_metrics':s.metrics(new),'source_instructions':len(rows),'table_sha256':hashlib.sha256(tp.read_bytes()).hexdigest(),'source_sha256':hashlib.sha256(sp.read_bytes()).hexdigest(),'full_runtime':'pending','blank_startup':'pending','proof_word_translation':'pending'}
(R/(stem+'-receipt.json')).write_text(json.dumps(record,indent=2)+'\n');print(json.dumps({k:v for k,v in record.items()if k!='native_to_dense'}))
