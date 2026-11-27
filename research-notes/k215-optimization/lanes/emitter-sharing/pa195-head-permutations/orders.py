from pathlib import Path
import sys,json,time,hashlib,itertools,collections
sys.dont_write_bytecode=True
H=Path(__file__).resolve().parent;L=H.parent.parent
sys.path.insert(0,str(L/'formula-encoding/pa196-backend'));import baseline as e
base=e.tree;oldrows=e.s.sites(base);oldg=e.s.graph_intervals(oldrows);heads,_=e.parse(base,503,2258)
forms={}
for mask in range(8):
 f=[x[0]for x in heads]
 for j,ix in enumerate([2,3,5]):
  if mask&(1<<j):_,p,(_,q,r)=f[ix];f[ix]=e.I(q,e.I(p,r))
 forms[mask]=f
rowtokens={m:[e.postfix(f)for f in fs]for m,fs in forms.items()}
rowwords={m:[sum((e.flat(e.mac[t])for t in ts),())for ts in rr]for m,rr in rowtokens.items()}
patterns=collections.defaultdict(list)
for q in e.sp.nodes(base):
 if e.s.boundary(q)==(0,0,False):
  w=e.flat(q)
  if len(w)<=1755:patterns[w[0]].append((w,q))
for k in patterns:patterns[k].sort(key=lambda v:-len(v[0]))
def cover(word):
 at=0;chunks=[]
 while at<len(word):
  for w,q in patterns[word[at]]:
   if word[at:at+len(w)]==w:chunks.append(q);at+=len(w);break
  else:raise ValueError(('uncovered',at))
 return chunks
start=time.monotonic();best=[];hist=collections.Counter();count=0;bestmask={};cut=False
for order in itertools.permutations(range(6)):
 for mask in range(8):
  if time.monotonic()-start>30:cut=True;break
  word=sum((rowwords[mask][i]for i in order),());chunks=cover(word)
  replacement=e.sp.serial(chunks);new=e.sp.apply_closed_splices(base,{(503,2258):replacement});metrics=e.s.metrics(new);count+=1;hist[metrics['dag_nodes']]+=1
  score=(metrics['dag_nodes'],metrics['maximum_zero_run'],metrics['maximum_depth'])
  r={'mask':mask,'order':order,'metrics':metrics,'chunks':len(chunks),'score':score}
  if mask not in bestmask or score<tuple(bestmask[mask]['score']):bestmask[mask]=r
  key=(score,mask,order)
  best.append((key,new,r));best.sort(key=lambda v:v[0]);best=best[:3]
 if cut:break
saved=[]
for rank,(_,new,r)in enumerate(best):
 rows=e.s.sites(new);ng=e.s.graph_intervals(rows);assert ng==e.s.graph_arithmetic(rows)[0]
 actual,_=e.parse(new,503,2258);assert [v[0]for v in actual]==[forms[r['mask']][i]for i in r['order']]
 for i in list(range(503))+list(range(2258,len(rows))):assert ng[i]==oldg[i]
 data=e.s.compact(rows);dest=H/f'order-cheap-{rank}.sites.json';dest.write_bytes(data)
 saved.append({**r,'source':str(dest),'sha256':hashlib.sha256(data).hexdigest(),'tokens':sum((rowtokens[r['mask']][i]for i in r['order']),()),'inverse_original_head_position':[r['order'].index(i)for i in range(6)],'startup50_path':rows[50][0],'startup50_unchanged':rows[50][0]==oldrows[50][0],'outside_path_changes':sum(rows[i][0]!=oldrows[i][0]for i in list(range(503))+list(range(2258,len(rows))))})
report={'method':'Longest closed-fragment cover,720 head orders times8 exchange masks,30-second cap; cheap screen only','count':count,'complete':not cut,'seconds':time.monotonic()-start,'dag_histogram':dict(sorted(hist.items())),'best_per_mask':bestmask,'saved':saved}
(H/'order-price-result.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps({k:v for k,v in report.items()if k not in ['saved','best_per_mask']}));print(json.dumps([ {k:v for k,v in x.items()if k!='tokens'}for x in saved]))
