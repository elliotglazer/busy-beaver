from pathlib import Path
import sys,json,time,hashlib,itertools,functools,collections
sys.dont_write_bytecode=True
H=Path(__file__).resolve().parent;ns={"__file__":str(H/'slot_parser.py')};exec(compile((H/'slot_parser.py').read_text().split('forms=[x[0]for x in heads];')[0],str(H/'slot_parser.py'),'exec'),ns)
e=ns['e'];base=ns['base'];slots=ns['slots'];cover=functools.lru_cache(maxsize=8000)(ns['cover']);macros=ns['macros'];heads=ns['heads'];rows0=ns['rows0'];g0=ns['g0'];flat0=ns['flat0'];optimize=ns['optimize']
forms=[h[0]for h in heads];rowtokens=[e.postfix(f)for f in forms];words=[sum((e.flat(macros[t])for t in ts),())for ts in rowtokens]
def replace(q,mp,p=''):
 if p in mp:return mp[p]
 return q if e.s.leaf(q)else(replace(q[0],mp,p+'0'),replace(q[1],mp,p+'1'))
start=time.monotonic();attempted=0;parsed=0;badcover=collections.Counter();hist=collections.Counter();best=[];identity=None
for order in itertools.permutations(range(6)):
 if time.monotonic()-start>25:break
 attempted+=1;expected=flat0[:503]+sum((words[i]for i in order),())+flat0[2258:];chunksets=[]
 for k,(lo,hi,p,q)in enumerate(slots):
  chunks,_=cover(expected[lo:hi])
  if chunks is None:badcover[k]+=1;break
  chunksets.append(chunks)
 if len(chunksets)!=len(slots):continue
 parsed+=1;new=replace(base,{p:e.sp.serial(chunks)for(_,_,p,_),chunks in zip(slots,chunksets)});m=e.s.metrics(new);hist[m['dag_nodes']]+=1
 bad=[i for i,(p,o,a)in enumerate(e.s.sites(new))if o=='CI'and a==1 and p.endswith('000000')]
 score=(m['dag_nodes'],m['maximum_zero_run'],m['maximum_depth'])
 if order==tuple(range(6)):assert new==base;identity={'exact':True,'metrics':m}
 else:
  best.append((score,order,new,chunksets));best.sort(key=lambda v:v[:2]);best=best[:2]
finished=attempted==720;out=[]
for rank,(score,order,new,chunksets)in enumerate(best):
 # Finish each selected candidate with the original bounded slot DP, budget permitting.
 did=False
 if time.monotonic()-start<28:
  for(lo,hi,p,q),chunks in zip(slots,chunksets):
   e.mac={str(i):t for i,t in enumerate(chunks)};new=optimize(new,lo,hi,tuple(e.mac),width=1,zero_bound=6)
  e.mac=macros;did=True
 rows=e.s.sites(new);g=e.s.graph_intervals(rows);assert g==e.s.graph_arithmetic(rows)[0];actual,_=e.parse(new,503,2258);assert[x[0]for x in actual]==[forms[i]for i in order]
 tokens=sum((rowtokens[i]for i in order),());canonical=e.sp.apply_closed_splices(base,{(503,2258):e.sp.serial([macros[t]for t in tokens])});assert g==e.s.graph_intervals(e.s.sites(canonical))
 outside=list(range(503))+list(range(2258,len(rows)));assert all(rows[i]==rows0[i]and g[i]==g0[i]for i in outside)
 raw=e.s.compact(rows);bad=[i for i,(p,o,a)in enumerate(rows)if o=='CI'and a==1 and p.endswith('000000')];dest=H/f'order-slots-{rank}.sites.json';dest.write_bytes(raw)
 out.append({'order':order,'inverse_original_head_position':[order.index(i)for i in range(6)],'metrics':e.s.metrics(new),'source':str(dest),'sha256':hashlib.sha256(raw).hexdigest(),'CI1_bad':bad,'exact_AST_CFG':True,'outside_paths_unchanged':True,'startup50_path':rows[50][0],'slot_DP_finished':did})
report={'method':'Corrected original-slot parser across720 ordinaryheadorders,25secondpricebudget then atmosttwo boundedslotDPs; no antecedentswaps mixed in.','attempted_orders':attempted,'all720_complete':finished,'parsed_orders':parsed,'failed_cover_by_slot':dict(badcover),'raw_dag_histogram':dict(sorted(hist.items())),'identity':identity,'seconds':time.monotonic()-start,'top':out}
(H/'corrected-orders-result.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report),flush=True)
