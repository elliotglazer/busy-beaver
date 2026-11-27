from pathlib import Path
import sys,json,hashlib,runpy
out=Path(__file__).resolve().parent;root=out.parents[1];old=root.parent/'nf-replication-20261119';sys.path.insert(0,str(old))
import phase_search as p
from collections import Counter
reg=runpy.run_path(str(old/'NF_AxCount_194/verify.py'))['register_program']
def get(n):
 nm='NF_Eight_Row_185' if n==185 else 'NF_Jpoint_'+str(n)
 return root/'packages'/(nm+'_Verification')/nm
def inputs(f):return json.loads((f/'source.sites.json').read_bytes())
res={}
for n in [185,187]:
 f=get(n);ss=inputs(f);names,ids,tt=p.load_table(f/'candidate.tm')
 cases,cat=p.make_cases(ss,ids,tt);assert all(p.python_check(tt,z,512) for z in cases)
 code=reg(ss); todo=[118];seen=set(todo)
 for k in todo:
  op,a,succ=code[k]
  assert (op,a)!=('CD',0)
  if (op,a)==('CI',0):continue
  for target in succ:
   if target not in seen:todo.append(target);seen.add(target)
 res[n]={'phase_count':len(cases),'phase_breakdown':cat,'cold_reachable_before_CI0':len(seen),'max_depth':max(len(s[0]) for s in ss),'halt_sites':[i for i,(a,k,r) in enumerate(ss) if k=='CD' and a.endswith('1')]}
s187,s188=map(inputs,map(get,[187,188]))
assert reg(s187)==reg(s188)
assert all((k!='CD' or a[-1]==b[-1]) for (a,k,x),(b,_,_) in zip(s187,s188))
res['187_vs_188']={'identical_normalized_graph_and_halt_flags':True,'changed_addresses':sum(a[0]!=b[0] for a,b in zip(s187,s188))}
edits=json.loads((get(185)/'descent/edits.json').read_bytes());res['185_descent']=[{'states':e['to_states'],'edits':len(e['edits']),'removed':e['removed'],'sha256':e['to_sha256']} for e in edits]
print(res);(out/'phase-and-layout.json').write_text(json.dumps(res,indent=2)+'\n')
