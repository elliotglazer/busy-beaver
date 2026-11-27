from pathlib import Path
import sys,json,hashlib,time
from functools import lru_cache
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE));import source_language as s
BASE=Path(r'C:\Users\glaze\Documents\Codex\2026-10-20\k230-pa-mm0\work\pa-mm0\reference\k215\upstream\sites215.json')
raw=BASE.read_bytes(); rows=json.loads(raw); t=s.tree(rows)
N=[]; intern={}
def node(x):
 if x not in intern:intern[x]=len(N);N.append(x)
 return intern[x]
def convert(t):return node(t if s.leaf(t) else (convert(t[0]),convert(t[1])))
root=convert(t)
def leaf(q):return isinstance(N[q][0],str)
@lru_cache(None)
def boundary(q):
 if leaf(q):
  o,a=N[q]
  return (1,0,False) if o=='CD' else (a,0,False) if o=='CB' else (0,a,False) if o=='CC' else (0,0,o=='CH')
 a,b=map(boundary,N[q]);return max(a[0]-1,b[0],0),max(a[1],b[1]-1,0),a[2]or b[2]
def reachable(q):
 seen=set();todo=[q]
 while todo:
  x=todo.pop()
  if x in seen:continue
  seen.add(x)
  if not leaf(x):todo.extend(N[x])
 return seen
@lru_cache(None)
def bounds(q):
 if leaf(q):return 0,0,1,0
 a,b=map(bounds,N[q]);lead=1+a[0];return lead,max(lead,a[1],b[1]),a[2]+b[2],1+max(a[3],b[3])
def stats(q):
 z=bounds(q);return {'dag_nodes':len(reachable(q)),'maximum_zero_run':z[1],'leaves':z[2],'maximum_depth':z[3]}
def rotations(q):
 if leaf(q):return
 a,b=N[q]
 if not leaf(b):
  c,d=N[b]
  if all(boundary(x)==(0,0,False) for x in (a,c,d)):yield 'left',node((node((a,c)),d))
 if not leaf(a):
  c,d=N[a]
  if all(boundary(x)==(0,0,False) for x in (c,d,b)):yield 'right',node((c,node((d,b))))
def replace(q,old,new):
 @lru_cache(None)
 def go(q):
  if q==old:return new
  if leaf(q):return q
  return node(tuple(map(go,N[q])))
 return go(q)
def expand(q,p=''):
 if leaf(q):return [[p,*N[q]]]
 return expand(N[q][0],p+'0')+expand(N[q][1],p+'1')
def runs(root,rounds):
 hist=[]
 for rnd in range(rounds):
  before=stats(root); candidates=[]
  for q in sorted(reachable(root)):
   for direction,new in rotations(q):
    r=replace(root,q,new);v=stats(r)
    if v['maximum_zero_run']<=6:
     candidates.append((v['dag_nodes'],v['maximum_depth'],q,direction,new,r,v))
  candidates.sort(key=lambda x:x[:4])
  if not candidates:break
  best=candidates[0];hist.append({'round':rnd,'before':before,'best':best[6],'rotatable':len(candidates),'direction':best[3],'node':best[2]})
  if best[0]>=before['dag_nodes']:break
  root=best[5]
 return root,hist
start=time.monotonic();new,hist=runs(root,30)
report={'baseline_sha256':hashlib.sha256(raw).hexdigest(),'baseline':stats(root),'final':stats(new),'history':hist,'seconds':time.monotonic()-start,'scope':'Closed-factor DAG rotations only; exact full source CFG checked below; no physical machine or runtime claim.'}
newrows=expand(new);assert [r[1:]for r in newrows]==[r[1:]for r in rows]
assert s.graph_arithmetic(rows)[0]==s.graph_arithmetic(newrows)[0]==s.graph_intervals(newrows)
report['same_primitive_word_and_full_guarded_cfg']=True
(HERE/'rotation-result.json').write_text(json.dumps(report,indent=2)+'\n')
if new!=root:(HERE/'rotation-sites.json').write_bytes(s.compact(newrows))
print(json.dumps(report,indent=2))
