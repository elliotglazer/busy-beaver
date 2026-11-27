from pathlib import Path
import sys,json,hashlib
HERE=Path(__file__).resolve().parent;sys.path[:0]=[str(HERE),str(HERE.parent/'formula-encoding/pa196-backend')]
import baseline as e
from pa_dup import dup
from pa_retention import examine
src=HERE.parent/'formula-encoding/pa196-backend/pa-head-permuted-0.json';t=e.s.tree(json.loads(src.read_text()));stack=[];matches=[]
for k,a,z in e.tokenize(t,503,4209):
 if k in ('a','b','c','F','Z'):node=k;start=a
 else:
  right,_,_=stack.pop();left,start,_=stack.pop();node=(k,right,left)if k=='Q'else(k,left,right)
 if stack and stack[-1][0]==node and stack[-1][2]==start:matches.append({'ast':node,'first_start':stack[-1][1],'start':start,'end':z,'saved':z-start-20})
 stack.append((node,start,z))
selected=[]
for m in sorted(matches,key=lambda r:r['saved'],reverse=True):
 if m['saved']<=0:continue
 if any(not(m['end']<=x['start']or x['end']<=m['start'])for x in selected):continue
 selected.append(m)
new=e.sp.apply_closed_splices(t,{(x['start'],x['end']):dup for x in selected});rows=e.s.sites(new);assert e.s.graph_intervals(rows)==e.s.graph_arithmetic(rows)[0]
p=HERE/'pa-dup-all.json';p.write_bytes(e.s.compact(rows));r=examine(p);r['matches']=matches;r['selected']=selected;(HERE/'pa-dup-all-result.json').write_text(json.dumps(r,indent=2)+'\n')
print(json.dumps({k:r[k]for k in ['source','metrics','new_roles','fixed_states','matches','selected']}),flush=True)
