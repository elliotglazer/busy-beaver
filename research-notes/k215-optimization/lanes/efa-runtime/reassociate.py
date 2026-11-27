from pathlib import Path
from functools import lru_cache
import sys,json,hashlib,time
HERE=Path(__file__).resolve().parent;LANES=HERE.parent
sys.path[:0]=[str(LANES/'efa-machine'),str(LANES/'physical-folds')]
import price_efa_sum as p
from ci1_tail_guard import ci1_bad_sites
s,sp=p.s,p.q.sp
@lru_cache(None)
def measure(t):
 if s.leaf(t):return 0,0,0
 a,b=measure(t[0]),measure(t[1]);lead=a[0]+1
 return lead,max(lead,a[1],b[1]),1+max(a[2],b[2])
@lru_cache(None)
def nodes(t):return frozenset([t])if s.leaf(t)else nodes(t[0])|nodes(t[1])|{t}
def main():
 start=time.monotonic();raw=(LANES/'efa-machine/efa-sum-optimized.sites.json').read_bytes();assert hashlib.sha256(raw).hexdigest()=='f848082e5815da43ff2821645b1ccca661de5e066466ca2dcef36806658f76d9'
 rows=json.loads(raw);tree=s.tree(rows);lo=69;parts=[];ranges=[]
 for i,f in enumerate(p.axes):
  length=sum(len(p.m.d.flat(p.m.mac[t]))for t in p.q.tokens(f));forest=sp.closed_forest(tree,lo,lo+length);assert len(forest)==1
  parts.append(forest[0]);ranges.append([lo,lo+length]);lo+=length
 assert lo==6619
 D={}
 for i,t in enumerate(parts):D[i,i+1]=[t]
 fixed=frozenset().union(*(nodes(t)for t in parts))
 for size in range(2,len(parts)+1):
  for i in range(len(parts)-size+1):
   j=i+size;candidates={}
   for k in range(i+1,j):
    for a in D[i,k]:
     for b in D[k,j]:
      t=(a,b);lead,zero,depth=measure(t)
      if zero>6:continue
      score=(depth,len(nodes(t)-fixed),lead)
      candidates[t]=score
   kept=[];by_lead={}
   for t,score in sorted(candidates.items(),key=lambda r:r[1]):
    lead=measure(t)[0]
    if by_lead.get(lead,0)>=3:continue
    kept.append(t);by_lead[lead]=by_lead.get(lead,0)+1
   assert kept,(i,j);D[i,j]=kept
 results=[]
 for i,t in enumerate(D[0,len(parts)]):
  new=sp.apply_closed_splices(tree,{(69,6619):t});nr=s.sites(new)
  assert p.m.d.flat(new)==p.m.d.flat(tree)
  assert s.graph_intervals(nr)==s.graph_intervals(rows)==s.graph_arithmetic(nr)[0]
  bad=ci1_bad_sites(nr);metrics=s.metrics(new)
  if bad or metrics['maximum_depth']>48:continue
  data=s.compact(nr);name=f'efa20-runtime-{len(results)}.sites.json';(HERE/name).write_bytes(data)
  results.append({'file':name,'sha256':hashlib.sha256(data).hexdigest(),'metrics':metrics,'canonical_CI1_bad_sites':bad,'full_word_and_CFG_preserved':True,'changed_interval':[69,6619]})
  if len(results)>=3:break
 report={'baseline_sha256':hashlib.sha256(raw).hexdigest(),'baseline':s.metrics(tree),'results':results,'seconds':time.monotonic()-start,'scope':'Closed-association changes only; candidate20 arithmetic/calculus calibration remains open.'}
 (HERE/'reassociation.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report),flush=True)
if __name__=='__main__':main()
