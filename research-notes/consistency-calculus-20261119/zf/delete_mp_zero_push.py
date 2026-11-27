"""Remove only MP-success's push-zero, preserving every shared AX occurrence.

This changes successful MP's stack effect and needs proof-word padding.
It preserves the original return instruction and its cold-start transition.
"""
from pathlib import Path
import json, hashlib
R=Path(__file__).resolve().parent
ns={'__file__':str(R/'source_rotations.py')}
exec(compile((R/'source_rotations.py').read_text().split('parents=defaultdict(list)')[0],'setup','exec'),ns)
base,s,tree,at=[ns[x]for x in('base','s','tree','at')]
old=s.sites(tree)
assert old[4302:4321]==s.sites(s.subtree(tree,'1010101110'),'1010101110')
assert len(old[4302:4321])==19
assert s.boundary(s.subtree(tree,'1010101110'))==(0,0,False)
assert at['10101011']==114 and at['101010111']==85 and at['1010101111']==99
assert base[114,1]==(1,1,85)
T=dict(base);T[114,1]=(1,1,99)
rows=[]
for p,op,arg in old:
    if p.startswith('1010101110'):continue
    if p.startswith('1010101111'):p='101010111'+p[len('1010101111'):]
    rows.append([p,op,arg])
new=s.tree(rows)
assert len(rows)==4322 and s.graph_intervals(rows)==s.graph_arithmetic(rows)[0]
seen=set();todo=[0]
while todo:
    q=todo.pop()
    if q==209 or q in seen:continue
    seen.add(q);todo.extend(T[q,b][2]for b in(0,1))
T={k:v for k,v in T.items()if k[0]in seen}
duplicates=[]
states=sorted(seen)
for q in states:
    for r in states:
        if q<r and (T[q,0],T[q,1])==(T[r,0],T[r,1]):duplicates.append([q,r])
names={q:i for i,q in enumerate(states)};names[209]=len(states)
stem='mp-no-zero-push'+str(len(states))
tp=R/(stem+'.tm');sp=R/(stem+'.sites.json')
tp.write_text(''.join(f'{names[q]} {b} {w} {"R"if d==1 else"L"} {names[t]}\n'for(q,b),(w,d,t)in sorted(T.items())))
sp.write_bytes(s.compact(rows))
out={'status':'UNACCEPTED_SEMANTIC_CANDIDATE','working_states':len(states),'rows':len(T),'source_instructions':len(rows),'native_to_dense':names,'changed_native_rows':[[114,1,[1,1,85],[1,1,99]]],'deleted_source_ordinals':[4302,4320],'deleted_source_prefix':'1010101110','promoted_source_prefix':'1010101111','identical_row_pairs':duplicates,'source_metrics':s.metrics(new),'table_sha256':hashlib.sha256(tp.read_bytes()).hexdigest(),'source_sha256':hashlib.sha256(sp.read_bytes()).hexdigest(),'semantic_effect':'Successful MP no longer pushes zero on the stack. AX and original CC3 return are unchanged.','full_runtime':'pending','blank_startup':'pending','proof_word_translation':'pending'}
(R/(stem+'-receipt.json')).write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps({k:v for k,v in out.items()if k!='native_to_dense'}))
