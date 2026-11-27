"""Move the global scratch increment into the conditional-tail suffix.

The chronological program and complete CFG are checked unchanged. This
makes the new CD5 address end in00, allowing its existing native43 donor
to be tested without changing its operation. The final root continue
changes from depth3 to depth2 because its source address loses one bit.
"""
from pathlib import Path
import json,hashlib
R=Path(__file__).resolve().parent
ns={'__file__':str(R/'conditional_shift_compile.py')}
exec(compile((R/'conditional_shift_compile.py').read_text().split('variants=[]')[0],'setup','exec'),ns)
s=ns['s']
stem0='conditional-shift-reuse-inc-209'
oldrows=json.loads((R/(stem0+'.sites.json')).read_text());tree=s.tree(oldrows)
left=s.subtree(tree,'0');fetch=s.subtree(tree,'100');choose=s.subtree(tree,'1010');tail=s.subtree(tree,'1011')
newtree=(left,((fetch,(choose,(tail,('CI',6)))),('CC',2)))
rows=s.sites(newtree)
assert [x[1:]for x in oldrows[:-1]]==[x[1:]for x in rows[:-1]]
assert s.graph_intervals(oldrows)==s.graph_intervals(rows)==s.graph_arithmetic(rows)[0]
rec=json.loads((R/(stem0+'-receipt.json')).read_text());inv={v:int(k)for k,v in rec['native_to_dense'].items()}
base={(inv[int(q)],int(b)):(int(w),1 if d=='R'else -1,inv[int(t)])for q,b,w,d,t in(l.split()for l in(R/(stem0+'.tm')).read_text().splitlines())}
# Reuse43 for both H leaves, but their changed suffixes need full replay.
# Three CI6 choices test generic code and two existing suffix-sensitive leaves.
for label,ci6 in [('generic',211),('native12',12),('native58',58)]:
 T={k:(w,d,43 if t==210 else t)for k,(w,d,t)in base.items()if k[0]!=210}
 if ci6==211:T[211,0]=(0,1,47);T[211,1]=(0,1,56)
 T[210,0]=(0,1,213);T[210,1]=(1,1,ci6)
 T[129,1]=(1,1,210)
 T[128,1]=(0,-1,15)
 seen=set();todo=[0]
 while todo:
  q=todo.pop()
  if q==209 or q in seen:continue
  seen.add(q);todo.extend(T[q,b][2]for b in(0,1))
 names={q:i for i,q in enumerate(sorted(seen))};names[209]=len(seen)
 stem='conditional-shift-reassociate-'+label+'-'+str(len(seen))
 tp=R/(stem+'.tm');sp=R/(stem+'.sites.json')
 tp.write_text(''.join(f'{names[q]} {b} {w} {"R"if d==1 else"L"} {names[t]}\n'for(q,b),(w,d,t)in sorted(T.items())if q in seen));sp.write_bytes(s.compact(rows))
 out={**rec,'stem':stem,'status':'SOURCE_CFG_EQUAL_LITERAL_UNVERIFIED','native_to_dense':names,'working_states':len(seen),'source_metrics':s.metrics(newtree),'table_sha256':hashlib.sha256(tp.read_bytes()).hexdigest(),'source_sha256':hashlib.sha256(sp.read_bytes()).hexdigest(),'reassociation':'Global CI6 moved after conditional tail inside1011; final CC3 becomes CC2 at11.'}
 (R/(stem+'-receipt.json')).write_text(json.dumps(out,indent=2)+'\n');print(stem)
