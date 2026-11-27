from pathlib import Path
exec((Path(__file__).parent/'rotation_search.py').read_text(encoding='utf-8-sig').split('start=time.monotonic();new,hist=')[0])
import random
rng=random.Random(215196)
base=root; basecost=stats(base)['dag_nodes']; best=(basecost,stats(base)['maximum_depth'],base)
beam=[(root,[])];visited={root};log=[];start=time.monotonic();evaluated=0;trace=[]
for depth in range(1,11):
 pool=[]
 for root,hist in beam:
  for q in sorted(reachable(root)):
   for direction,new in rotations(q):
    r=replace(root,q,new)
    if r in visited:continue
    visited.add(r);evaluated+=1;v=stats(r)
    if v['maximum_zero_run']>6 or v['dag_nodes']>basecost+2:continue
    h=hist+[(q,direction,new)];pool.append((v['dag_nodes'],v['maximum_depth'],rng.random(),r,h))
    if (v['dag_nodes'],v['maximum_depth'])<best[:2]:best=(v['dag_nodes'],v['maximum_depth'],r);trace=h
 if not pool:break
 pool.sort();chosen=pool[:12]
 remaining=pool[12:]
 chosen+=rng.sample(remaining,min(12,len(remaining)))
 beam=[(r,h)for c,d,noise,r,h in chosen]
 log.append({'depth':depth,'candidates':len(pool),'best':stats(best[2]),'unique_nodes_in_search':len(N),'seconds':time.monotonic()-start})
 if len(N)>180000 or time.monotonic()-start>35 or best[0]<basecost:break
new=best[2];newrows=expand(new)
assert [r[1:]for r in newrows]==[r[1:]for r in rows]
assert s.graph_arithmetic(rows)[0]==s.graph_arithmetic(newrows)[0]==s.graph_intervals(newrows)
report={'baseline':stats(base),'final':stats(new),'evaluated':evaluated,'seconds':time.monotonic()-start,'rounds':log,'seed':215196,'trace':trace,'scope':'Bounded heuristic closed rotations; no physical machine/state claim.','same_primitive_word_and_full_guarded_cfg':True}
(HERE/'plateau-result.json').write_text(json.dumps(report,indent=2)+'\n')
if new!=base:(HERE/'plateau-sites.json').write_bytes(s.compact(newrows))
print(json.dumps(report,indent=2))
