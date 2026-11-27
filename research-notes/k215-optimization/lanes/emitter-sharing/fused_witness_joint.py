from pathlib import Path
import sys,json,hashlib,itertools,time,collections,datetime
sys.dont_write_bytecode=True
H=Path(__file__).resolve().parent;L=H.parent;O=H/'fused-witness-joint';O.mkdir(exist_ok=True)
sys.path.insert(0,str(L/'formula-encoding/pa196-backend'));import baseline as e
raw=(L/'formula-encoding/pa196-backend/pa-round2-0-0-h5swap.json').read_bytes();base=e.s.tree(json.loads(raw));forest,_=e.parse(base,503,2258)
forms={'rho6':forest[0][0],'rho4':forest[1][0],'rho5':forest[3][0],'rho2':forest[5][0]};forms['W']=e.Nn(e.Q('a',e.I(e.E('a','b'),e.Nn(e.I(e.R('b','c'),e.R('a','c'))))))
# Intern the original DAG once. Candidate additions use only small per-candidate masks.
N=[];IDs={};masks=[];stats=[];flat=[]
def node(t):
 if t in IDs:return IDs[t]
 if e.s.leaf(t):children=None
 else:children=(node(t[0]),node(t[1]))
 i=len(N);IDs[t]=i;N.append(t);masks.append((1<<i)if children is None else masks[children[0]]|masks[children[1]]|(1<<i))
 if children is None:stats.append((0,0,0));flat.append((t,))
 else:
  a,b=children;la,za,da=stats[a];lb,zb,db=stats[b];stats.append((1+la,max(1+la,za,zb),1+max(da,db)));flat.append(flat[a]+flat[b])
 return i
root=node(base);assert len(N)==196
pairs={(IDs[t[0]],IDs[t[1]]):i for i,t in enumerate(N)if not e.s.leaf(t)}
patterns=collections.defaultdict(list)
for i,t in enumerate(N):
 if e.s.boundary(t)==(0,0,False)and len(flat[i])<=1673:patterns[flat[i][0]].append((flat[i],i))
for arr in patterns.values():arr.sort(key=lambda x:-len(x[0]))
HOLE=-1
def context(t,lo=0):
 hi=lo+e.sp.size(t)
 if hi<=503 or lo>=2258:return IDs[t]
 if 503<=lo and hi<=2258:return HOLE if lo==503 else None
 a=context(t[0],lo);b=context(t[1],lo+e.sp.size(t[0]))
 return b if a is None else a if b is None else(a,b)
ctx=context(base)
perms=list(itertools.permutations('abc'))
def rename(f,d):return d.get(f,f)if isinstance(f,str)else(f[0],rename(f[1],d),rename(f[2],d))
variants={}
for name,f in forms.items():
 variants[name]=[]
 for perm in perms:
  ff=rename(f,dict(zip('abc',perm)));tok=e.postfix(ff);word=sum((e.flat(e.mac[k])for k in tok),());variants[name].append((ff,tok,word))
orders=[x['order']for x in json.loads((H/'fused-witness-orders/selected.json').read_text())[:2]]
def cover(word):
 at=0;chunks=[]
 while at<len(word):
  for w,i in patterns[word[at]]:
   if word[at:at+len(w)]==w:chunks.append(i);at+=len(w);break
  else:raise AssertionError(at)
 return chunks

def evaluate(chunks,expand=False):
 local=dict(pairs);ms=list(masks);st=list(stats);defs={}
 def join(a,b):
  k=(a,b)
  if k in local:return local[k]
  i=len(ms);local[k]=i;defs[i]=k;ms.append(ms[a]|ms[b]|(1<<i));la,za,da=st[a];lb,zb,db=st[b];st.append((1+la,max(1+la,za,zb),1+max(da,db)));return i
 q=chunks[-1]
 for i in reversed(chunks[:-1]):q=join(i,q)
 def fill(c):return q if c==HOLE else c if isinstance(c,int)else join(fill(c[0]),fill(c[1]))
 r=fill(ctx);lead,zero,depth=st[r];score=(zero>6,ms[r].bit_count(),zero,depth)
 if not expand:return score
 def ex(i):return N[i]if i<len(N)else(ex(defs[i][0]),ex(defs[i][1]))
 return score,ex(r)
start=time.monotonic();count=0;hist=collections.Counter();valid=0;best=[];timed=False
for order in orders:
 for choices in itertools.product(range(6),repeat=5):
  if count>=20000 or time.monotonic()-start>=30:timed=True;break
  word=sum((variants[name][choice][2]for name,choice in zip(order,choices)),());chunks=cover(word);score=evaluate(chunks);count+=1;hist[score[1]]+=1;valid+=not score[0]
  rec=(score,count,order,choices,chunks)
  if len(best)<2 or score<best[-1][0]:best.append(rec);best.sort(key=lambda x:x[:2]);best=best[:2]
 if timed:break
saved=[]
for rank,(score,_,order,choices,chunks)in enumerate(best):
 sc,t=evaluate(chunks,True);assert sc==score;rows=e.s.sites(t);m=e.s.metrics(t);assert m['dag_nodes']==sc[1]and m['maximum_zero_run']==sc[2]and m['maximum_depth']==sc[3]
 assert e.s.graph_intervals(rows)==e.s.graph_arithmetic(rows)[0]
 parsed,_=e.parse(t,503,4127);expected=[variants[name][choice][0]for name,choice in zip(order,choices)];bundle=e.parse(base,2258,4209)[0][0][0];assert[f for f,_,_ in parsed]==expected+[bundle]
 out=e.s.compact(rows);(O/f'best-{rank}.sites.json').write_bytes(out)
 saved.append({'rank':rank,'order':order,'whole_row_permutations':[''.join(perms[i])for i in choices],'metrics':m,'source_sha256':hashlib.sha256(out).hexdigest(),'exact_AST_and_CFG':True,'CI1_tail_bad':[i for i,(p,o,a)in enumerate(rows)if o=='CI'and a==1 and p.endswith('000000')]})
report={'utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'candidate_cap':20000,'time_cap_seconds':30,'orders_considered':orders,'variants_per_row':6,'planned_combinations':len(orders)*6**5,'evaluated':count,'cap_reached':timed,'elapsed_seconds':time.monotonic()-start,'dag_histogram':dict(sorted(hist.items())),'zero6_count':valid,'best':saved,'scope':'Joint complete-family variable permutations, original closed-fragment reuse, no new word-layout sweep or allocation.'}
(O/'result.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report),flush=True)
