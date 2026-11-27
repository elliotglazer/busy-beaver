from pathlib import Path
import json,hashlib,time
HERE=Path(__file__).resolve().parent
exec((HERE/'rotation_search.py').read_text(encoding='utf-8-sig').split('start=time.monotonic();new,hist=')[0])
from source_splice import nodes as tree_nodes
SRC=HERE.parent/'formula-encoding'/'conditional-pointed'
OUT=HERE/'conditional-pointed-search';OUT.mkdir(exist_ok=True)
paths=sorted(p for p in SRC.glob('pa-*.json') if 'narrow-01' not in p.name and 'narrow-11' not in p.name)
allreports=[];start=time.monotonic()
for path in paths:
 raw=path.read_bytes();rows=json.loads(raw);t=s.tree(rows);base_tree_nodes=tree_nodes(t)
 N=[];intern={};boundary.cache_clear();bounds.cache_clear();root=convert(t)
 baseN=N.copy();baseintern=intern.copy();baseRoot=root;base_stats=stats(root)
 firsts=[]
 for q in sorted(reachable(baseRoot)):
  for direction,new in rotations(q):
   r=replace(baseRoot,q,new);v=stats(r)
   if v['maximum_zero_run']<=6 and v['maximum_depth']<=38 and v['dag_nodes']<=base_stats['dag_nodes']+1:firsts.append((q,direction))
 evaluated=0;kept={};firststart=time.monotonic()
 for fi,(q,dr) in enumerate(firsts):
  N=baseN.copy();intern=baseintern.copy();boundary.cache_clear();bounds.cache_clear()
  nn=dict(rotations(q))[dr];r=replace(baseRoot,q,nn)
  for q2 in sorted(reachable(r)):
   for dr2,n2 in rotations(q2):
    rr=replace(r,q2,n2);v=stats(rr);evaluated+=1
    if v['dag_nodes']>=base_stats['dag_nodes'] or v['maximum_zero_run']>6 or v['maximum_depth']>38:continue
    sr=expand(rr)
    if any(o=='CI' and a==1 and p.endswith('000000') for p,o,a in sr):continue
    data=s.compact(sr);sha=hashlib.sha256(data).hexdigest()
    if sha in kept:continue
    nt=s.tree(sr);added=len(tree_nodes(nt)-base_tree_nodes)
    kept[sha]={'first':[q,dr],'second':[q2,dr2],'metrics':v,'added_nodes':added,'rows':sr,'sha256':sha}
 best=sorted(kept.values(),key=lambda x:(x['metrics']['dag_nodes'],x['added_nodes'],x['metrics']['maximum_depth']))[:5]
 records=[]
 for i,x in enumerate(best):
  sr=x.pop('rows');assert [z[1:]for z in sr]==[z[1:]for z in rows]
  assert s.graph_arithmetic(sr)[0]==s.graph_intervals(sr)==s.graph_intervals(rows)
  filename=path.stem+'-rot-'+str(i)+'.json';(OUT/filename).write_bytes(s.compact(sr));x['file']=filename;records.append(x)
 report={'base':path.name,'base_sha256':hashlib.sha256(raw).hexdigest(),'base_metrics':base_stats,'first_moves':len(firsts),'evaluated':evaluated,'unique_improvements':len(kept),'seconds':time.monotonic()-firststart,'results':records}
 allreports.append(report);print(json.dumps(report),flush=True)
(OUT/'result.json').write_text(json.dumps({'seconds':time.monotonic()-start,'scope':'Two global closed rotations, intermediate DAG at most baseline+1; exact word, both CFGs, zero-run 6, depth 38, and CI1 tail guard. No physical or mathematical equivalence claim.','results':allreports},indent=2)+'\n')
