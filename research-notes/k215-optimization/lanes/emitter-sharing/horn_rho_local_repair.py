from pathlib import Path
import sys,json,hashlib
sys.dont_write_bytecode=True
H=Path(__file__).resolve().parent;L=H.parent;O=H/'horn-rho-replacement'
sys.path.insert(0,str(L/'formula-encoding/pa196-backend'));import baseline as e
CAP=96

def walk(t,p='',lo=0):
 hi=lo+e.sp.size(t)
 if e.s.leaf(t):return
 yield p,t,lo,hi
 yield from walk(t[0],p+'0',lo)
 yield from walk(t[1],p+'1',lo+e.sp.size(t[0]))

def replace(t,p,new):
 if not p:return new
 return (replace(t[0],p[1:],new),t[1])if p[0]=='0'else(t[0],replace(t[1],p[1:],new))

def score(t):
 m=e.s.metrics(t);bad=sum(o=='CI'and a==1 and p.endswith('000000')for p,o,a in e.s.sites(t))
 return(m['maximum_zero_run'],bad,m['dag_nodes'],m['maximum_depth'])

def choices(t):
 ns=list(walk(t));parents=[(p,q,lo,hi)for p,q,lo,hi in ns if lo<=71 and hi>=120]
 outer=sorted(parents,key=lambda x:len(x[0]),reverse=True)[:3]
 allowed={p for p,q,lo,hi in outer}
 for p,q,lo,hi in ns:
  if not (71<=lo and hi<=120)and p not in allowed:continue
  a,b=q
  if not e.s.leaf(a):
   c,d=a
   if all(e.s.boundary(x)==(0,0,False)for x in(c,d,b)):yield p,'right',replace(t,p,(c,(d,b))),[lo,hi]
  if not e.s.leaf(b):
   c,d=b
   if all(e.s.boundary(x)==(0,0,False)for x in(a,c,d)):yield p,'left',replace(t,p,((a,c),d)),[lo,hi]
results=[]
for name in ['pra','efa']:
 file=O/(name+'-rho-dummy2.sites.json');data=file.read_bytes();base=e.s.tree(json.loads(data));oldrows=e.s.sites(base);oldg=e.s.graph_intervals(oldrows)
 frontier=[(base,[])];seen={base};best=(score(base),base,[]);count=0
 for depth in range(3):
  pool=[]
  for t,hist in frontier:
   for p,dr,new,span in choices(t):
    if new in seen:continue
    seen.add(new);count+=1
    sc=score(new);nh=hist+[{'path':p,'direction':dr,'span':span}]
    if sc<best[0]:best=(sc,new,nh)
    pool.append((sc,new,nh))
    if count>=CAP:break
   if count>=CAP:break
  pool.sort(key=lambda x:x[0]);frontier=[(t,h)for sc,t,h in pool[:8]]
  if best[0][0]<=6 and best[0][1]==0 or count>=CAP or not frontier:break
 sc,new,hist=best;nr=e.s.sites(new);assert [r[1:]for r in nr]==[r[1:]for r in oldrows]
 assert e.s.graph_intervals(nr)==oldg==e.s.graph_arithmetic(nr)[0]
 raw=e.s.compact(nr);dest=O/(name+'-rho-dummy2-local.sites.json');dest.write_bytes(raw)
 rec={'name':name,'candidate_cap':CAP,'candidates':count,'max_rotation_depth':3,'score_before':score(base),'score_after':sc,'moves':hist,'source':str(dest),'source_sha256':hashlib.sha256(raw).hexdigest(),'same_word_and_both_CFGs':True,'metrics':e.s.metrics(new)}
 results.append(rec);print(json.dumps(rec),flush=True)
(O/'local-repair.json').write_text(json.dumps(results,indent=2)+'\n')
