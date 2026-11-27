from pathlib import Path
import sys,json,hashlib,collections
HERE=Path(__file__).resolve().parent;PA=HERE.parent/'formula-encoding'/'pa196-backend';sys.path.insert(0,str(PA));import baseline as e
BASE=PA/'pa-round2-0-0-h5swap.json';raw=BASE.read_bytes();rows=json.loads(raw);tree=e.s.tree(rows);g=e.s.graph_intervals(rows);assert g==e.s.graph_arithmetic(rows)[0]
preds=collections.defaultdict(set)
for i,(_,dest)in enumerate(g):
 for d in dest:preds[d].add(i)
pairs=[]
for i in range(len(rows)-1):
 p,o,a=rows[i];q,v,b=rows[i+1]
 if o==v=='CI' and a!=b and g[i][1]==[i+1] and preds[i+1]=={i}:
  cp=''
  for x,y in zip(p,q):
   if x!=y:break
   cp+=x
  n=e.s.subtree(tree,cp)
  pairs.append({'i':i,'regs':[a,b],'prefix':cp,'node_leaves':e.sp.size(n),'node_sha':hashlib.sha256(e.s.compact(e.s.sites(n))).hexdigest(),'left_path':p[len(cp):],'right_path':q[len(cp):]})
OUT=HERE/'increment-commutation';OUT.mkdir(exist_ok=True)
report={'source':str(BASE),'source_sha256':hashlib.sha256(raw).hexdigest(),'metrics':e.s.metrics(tree),'qualifying_pairs':len(pairs),'register_pairs':dict(collections.Counter(str(x['regs'])for x in pairs)),'node_sizes':dict(collections.Counter(x['node_leaves']for x in pairs)),'pairs':pairs,'semantic_basis':'Two adjacent unconditional increments on distinct registers commute when the second instruction has the first as its sole predecessor. No source branch or successor changes.'}
(OUT/'census.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({k:v for k,v in report.items()if k!='pairs'},indent=2))
