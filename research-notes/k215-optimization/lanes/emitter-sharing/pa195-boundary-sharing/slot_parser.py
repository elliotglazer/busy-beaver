from pathlib import Path
import sys,json,time,hashlib,collections
sys.dont_write_bytecode=True
H=Path(__file__).resolve().parent;H.mkdir(exist_ok=True);L=H.parent.parent
sys.path.insert(0,str(L/'formula-encoding/pa196-backend'));import baseline as e
from pa_word_dp import optimize
base=e.tree;rows0=e.s.sites(base);g0=e.s.graph_intervals(rows0);flat0=e.flat(base)
heads,_=e.parse(base,503,2258);macros=dict(e.mac)
slots=[]
def gather(q,p='',lo=0):
 hi=lo+e.sp.size(q)
 if hi<=503 or lo>=2258:return
 if 503<=lo and hi<=2258:
  assert e.s.boundary(q)==(0,0,False);slots.append((lo,hi,p,q));return
 if not e.s.leaf(q):gather(q[0],p+'0',lo);gather(q[1],p+'1',lo+e.sp.size(q[0]))
gather(base)
patterns=collections.defaultdict(list)
for q in e.sp.nodes(base):
 if e.s.boundary(q)==(0,0,False):
  w=e.flat(q);patterns[w[0]].append((w,q))
for k in patterns:patterns[k].sort(key=lambda v:-len(v[0]))
def cover(word):
 # Fewest existing closed fragments, with deterministic preference for long first fragment.
 best={len(word):(0,[])}
 for i in range(len(word)-1,-1,-1):
  candidates=[]
  for w,q in patterns[word[i]]:
   j=i+len(w)
   if j in best and word[i:j]==w:candidates.append((1+best[j][0],-len(w),[q]+best[j][1]))
  if candidates:score,_,qs=min(candidates,key=lambda v:v[:2]);best[i]=(score,qs)
 if 0 not in best:return None,sorted(best)
 return best[0][1],None
forms=[x[0]for x in heads];results=[];started=time.monotonic()
for mask in range(8):
 assert mask==0 or results[0]['exact_identity'], 'Identity gate must pass before variant construction'
 fs=list(forms)
 for j,ix in enumerate([2,3,5]):
  if mask&(1<<j):_,p,(_,q,r)=fs[ix];fs[ix]=e.I(q,e.I(p,r))
 tokens=sum((e.postfix(f)for f in fs),());word=sum((e.flat(macros[t])for t in tokens),());expected=flat0[:503]+word+flat0[2258:]
 new=base;details=[];failed=False;start=time.monotonic()
 for lo,hi,p,old in slots:
  chunks,reachable=cover(expected[lo:hi])
  if chunks is None:
   details.append({'span':[lo,hi],'path':p,'status':'NO_CLOSED_FRAGMENT_COVER','backwards_reachable_offsets':reachable[:20]});failed=True;break
  e.mac={str(i):q for i,q in enumerate(chunks)}
  try:new=optimize(new,lo,hi,tuple(e.mac),width=1,zero_bound=6)
  except Exception as ex:details.append({'span':[lo,hi],'status':'DP_ERROR','error':str(ex)});failed=True;break
  details.append({'span':[lo,hi],'path':p,'closed_chunks':len(chunks),'chunk_lengths':[len(e.flat(q))for q in chunks]})
 e.mac=macros
 r={'mask':mask,'slots':details,'seconds':time.monotonic()-start,'failed':failed}
 if not failed:
  rows=e.s.sites(new);g=e.s.graph_intervals(rows);assert e.flat(new)==expected;assert g==e.s.graph_arithmetic(rows)[0]
  canonical=e.sp.apply_closed_splices(base,{(503,2258):e.sp.serial([macros[t]for t in tokens])});assert g==e.s.graph_intervals(e.s.sites(canonical))
  actual,_=e.parse(new,503,2258);assert[x[0]for x in actual]==fs
  outside=list(range(503))+list(range(2258,len(rows)));assert all(rows[i]==rows0[i]for i in outside);assert all(g[i]==g0[i]for i in outside)
  metric=e.s.metrics(new);bad=[i for i,(p,o,a)in enumerate(rows)if o=='CI'and a==1 and p.endswith('000000')];raw=e.s.compact(rows)
  r.update(metrics=metric,exact_identity=new==base,sha256=hashlib.sha256(raw).hexdigest(),outside_paths_preserved=True,full_CFG_verified=True,AST_verified=True,CI1_bad=bad,startup0_path=rows[0][0],startup50_path=rows[50][0])
  if mask==0 or(metric['dag_nodes']<=182 and metric['maximum_zero_run']<=6 and not bad):
   path=H/f'slots-mask{mask}.sites.json';path.write_bytes(raw);r['saved_source']=str(path)
 results.append(r);print(json.dumps(r),flush=True)
(H/'slot-parser-result.json').write_text(json.dumps({'source_sha256':hashlib.sha256(e.s.compact(rows0)).hexdigest(),'slots':[{'lo':lo,'hi':hi,'path':p,'size':hi-lo}for lo,hi,p,_ in slots],'dictionary_closed_trees':sum(map(len,patterns.values())),'method':'Minimal-cover parser over every original closed subtree; preserve nine original attachment slots; existing width1DP over parsed fragments.','seconds':time.monotonic()-started,'results':results},indent=2)+'\n')
