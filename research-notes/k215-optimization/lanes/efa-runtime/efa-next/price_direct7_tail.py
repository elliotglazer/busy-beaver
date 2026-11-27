from pathlib import Path
import sys,json,hashlib,itertools
sys.dont_write_bytecode=True
H=Path(__file__).resolve().parent;L=H.parents[1]
sys.path.insert(0,str(L/'formula-encoding/pa196-backend'));import baseline as e
sys.path.insert(0,str(L/'physical-folds'));from ci1_tail_guard import ci1_bad_sites
sys.path.insert(0,str(L/'q-machine'));import q_pa_cleanup as cleanup
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
source=H/'efa19-identity25.sites.json';assert sha(source)=='f49f470d3d4c00cd00d02760b77f3bdce89cd96edb6512a8f4e64f74eaca3ebc'
rows=json.loads(source.read_text());old=e.s.tree(rows);oldg=e.s.graph_intervals(rows)
assert len(rows)==6513 and rows[6511][1:]==['CI',6] and rows[6393][1:]==['CB',1]
def balance(xs):
 if len(xs)==1:return xs[0]
 k=len(xs)//2;return balance(xs[:k]),balance(xs[k:])
def clear(r):return (('CD',r),('CC',1))
tail=e.sp.serial(e.sp.closed_forest(old,6508,6511))
pre=e.sp.apply_closed_splices(old,{(6508,6511):(tail,balance([('CI',6)]*6))})
prices=[]
for perm in itertools.permutations([3,4,5]):
 for assoc in ['left','right']:
  a,b,c=map(clear,perm);block=((a,b),c)if assoc=='left'else(a,(b,c))
  mid=cleanup.replace_guard(pre,6359,6393,block)
  new=e.sp.apply_closed_splices(mid,{(6197,6359):e.mac['Z']})
  rr=e.s.sites(new);gg=e.s.graph_intervals(rr);assert gg==e.s.graph_arithmetic(rr)[0]
  edits=[(6197,6359,e.sp.size(e.mac['Z'])),(6359,6393,e.sp.size(block)),(6508,6511,9)]
  def remap(i):
   shift=0
   for lo,hi,size in edits:
    if i<=lo:break
    assert i>=hi,('outside entry',i,lo,hi)
    shift+=size-(hi-lo)
   return i+shift
  cnt=0
  for i in range(len(rows)):
   if any(lo<=i<hi for lo,hi,_ in edits):continue
   j=remap(i);assert rr[j][1:]==rows[i][1:],(i,j)
   assert gg[j]==[oldg[i][0],[remap(k)for k in oldg[i][1]]],(i,j,gg[j],oldg[i]);cnt+=1
  metric=e.s.metrics(new);bad=ci1_bad_sites(rr)
  prices.append((metric,perm,assoc,new,bad,cnt))
best=min(prices,key=lambda x:(x[0]['dag_nodes'],x[0]['maximum_zero_run'],x[0]['maximum_depth'],x[1],x[2]))
m,perm,assoc,new,bad,cnt=best;rr=e.s.sites(new)
out=H/'efa19-identity25-direct7-tail.sites.json';out.write_bytes(e.s.compact(rr))
r={'status':'DIRECT_TARGET7_SOURCE_PRICE','source':str(out),'source_sha256':sha(out),'parent_sha256':sha(source),'old_metrics':e.s.metrics(old),'metrics':m,'all19_Horn_rows_unchanged':True,'outside_word_and_CFG_rows':cnt,'CI1_bad_sites':bad,'clear_order':perm,'clear_association':assoc,'startup0_path':rr[0][0],'startup50_path':rr[50][0],'direct_halt_target':7,'bridge_removed':True,'scope':'Source price and outside CFG check. Small-code Horn invariant and target adapter remain separate obligations.','all_prices':[{'metric':m,'order':p,'assoc':a,'bad':z}for m,p,a,t,z,n in prices]}
(H/'direct7-tail-price.json').write_text(json.dumps(r,indent=2)+'\n');print(json.dumps({k:v for k,v in r.items()if k!='all_prices'},indent=2))
