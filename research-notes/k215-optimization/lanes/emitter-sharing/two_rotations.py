from pathlib import Path
exec((Path(__file__).parent/'rotation_search.py').read_text(encoding='utf-8-sig').split('start=time.monotonic();new,hist=')[0])
import time
baseN=N.copy();baseintern=intern.copy();baseRoot=root
firsts=[]
for q in sorted(reachable(baseRoot)):
 for direction,new in rotations(q):
  r=replace(baseRoot,q,new);v=stats(r)
  if v['maximum_zero_run']<=6 and v['dag_nodes']<=203:firsts.append((q,direction))
evaluated=0;found=[];start=time.monotonic()
for fi,(q,dr)in enumerate(firsts):
 N=baseN.copy();intern=baseintern.copy();boundary.cache_clear();bounds.cache_clear()
 nn=dict(rotations(q))[dr];r=replace(baseRoot,q,nn)
 for q2 in sorted(reachable(r)):
  for dr2,n2 in rotations(q2):
   rr=replace(r,q2,n2);v=stats(rr);evaluated+=1
   if v['dag_nodes']>=202 or v['maximum_zero_run']>6:continue
   sr=expand(rr);newt=s.tree(sr);oldset=set(baseN);newset={N[q] for q in reachable(rr)}
   # Node identifiers cannot be compared directly across runs; compare actual trees.
   added=len(__import__('source_splice').nodes(newt)-__import__('source_splice').nodes(t))
   found.append({'first':[q,dr],'second':[q2,dr2],'metrics':v,'added_nodes':added,'rows':sr})
   print('found',v,added,flush=True)
print('done',len(firsts),evaluated,len(found),time.monotonic()-start,flush=True)
found.sort(key=lambda x:(x['metrics']['dag_nodes'],x['added_nodes'],x['metrics']['maximum_depth']))
records=[]
for i,x in enumerate(found[:5]):
 sr=x.pop('rows');assert [a[1:]for a in sr]==[a[1:]for a in rows];assert s.graph_arithmetic(sr)[0]==s.graph_intervals(sr)==s.graph_intervals(rows)
 raw=s.compact(sr);fn=f'two-rotation-{i}.json';(HERE/fn).write_bytes(raw);x.update(file=fn,sha256=hashlib.sha256(raw).hexdigest());records.append(x)
(HERE/'two-rotations-result.json').write_text(json.dumps({'first_moves':len(firsts),'evaluated':evaluated,'improvements_found':len(found),'seconds':time.monotonic()-start,'results':records},indent=2)+'\n')
