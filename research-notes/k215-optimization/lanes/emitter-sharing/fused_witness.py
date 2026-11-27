from pathlib import Path
import sys,json,hashlib,itertools,time
sys.dont_write_bytecode=True
H=Path(__file__).resolve().parent;L=H.parent;O=H/'fused-witness';O.mkdir(exist_ok=True)
sys.path.insert(0,str(L/'formula-encoding/pa196-backend'));import baseline as e
from pa_word_dp import optimize
p=L/'formula-encoding/pa196-backend/pa-round2-0-0-h5swap.json';raw=p.read_bytes();assert hashlib.sha256(raw).hexdigest()=='cb95a219e1f4fd9fbd620fd1667312ef31975c24457adf23a01c45fa86aee8bb'
old=e.s.tree(json.loads(raw));og=e.s.graph_intervals(e.s.sites(old));forest,_=e.parse(old,503,4209);heads=[f for f,_,_ in forest]
results=[];best={}
for place in ['witness','rho3']:
 remove=(1085,1381)if place=='witness'else(1677,1908)
 shrunk=e.sp.apply_closed_splices(old,{remove:None});lo,hi=(1381,1612)if place=='witness'else(1085,1381)
 for perm in itertools.permutations('abc'):
  y,a,d=perm;formula=e.Nn(e.Q(y,e.I(e.E(y,a),e.Nn(e.I(e.R(a,d),e.R(y,d))))))
  toks=e.postfix(formula);start=time.monotonic();new=optimize(shrunk,lo,hi,toks,width=2);rows=e.s.sites(new);ng=e.s.graph_intervals(rows);assert ng==e.s.graph_arithmetic(rows)[0]
  size=sum(e.sp.size(e.mac[t])for t in toks);delta=527-size;assert len(rows)==4363-delta
  actual,_=e.parse(new,503,4209-delta)
  expect=heads[:2]+([heads[3],formula]if place=='witness'else[formula,heads[3]])+heads[5:]
  assert [f for f,_,_ in actual]==expect
  edits=[(1085,1381,0 if place=='witness'else size),(1677,1908,size if place=='witness'else 0)]
  def pos(i):return i+sum(n-(b-a)for a,b,n in edits if b<=i)
  def dest(i):
   for a,b,n in edits:
    if a<=i<b:
     assert i==a,('incoming edge to interior',i,a,b)
     return pos(a)
   return pos(i)
  outside=0
  for i,(op,ds)in enumerate(og):
   if any(a<=i<b for a,b,n in edits):continue
   assert ng[pos(i)]==[op,[dest(d)for d in ds]],(place,perm,i);outside+=1
  metric=e.s.metrics(new);bad=[i for i,(p,op,a)in enumerate(rows)if op=='CI'and a==1 and p.endswith('000000')]
  data=e.s.compact(rows);r={'place':place,'y_a_d':''.join(perm),'formula':formula,'metrics':metric,'new_row_leaves':size,'outside_CFG_checked':outside,'CI1_tail_bad':bad,'source_sha256':hashlib.sha256(data).hexdigest(),'seconds':time.monotonic()-start}
  results.append(r);score=(metric['maximum_zero_run']>6,bool(bad),metric['dag_nodes'],metric['maximum_depth'])
  if place not in best or score<best[place][0]:best[place]=(score,data,r)
  print(json.dumps({k:v for k,v in r.items()if k!='formula'}),flush=True)
for place,(score,data,r)in best.items():(O/(place+'-best.sites.json')).write_bytes(data)
(O/'result.json').write_text(json.dumps({'parent_sha256':hashlib.sha256(raw).hexdigest(),'scope':'Formula/source pricing only. Container-first witness orientation independently reviewed. Mathematical equivalence pending acceptance; no allocation or promotion.','results':results,'best':{k:r for k,(s,b,r)in best.items()}},indent=2)+'\n')
