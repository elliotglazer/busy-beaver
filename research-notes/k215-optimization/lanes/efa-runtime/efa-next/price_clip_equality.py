from pathlib import Path
import sys,json,hashlib,importlib.util,itertools
sys.dont_write_bytecode=True
H=Path(__file__).resolve().parent;L=H.parents[1]
sys.path.insert(0,str(L/'formula-encoding/pa196-backend'));import baseline as e
sys.path.insert(0,str(L/'physical-folds'));from ci1_tail_guard import ci1_bad_sites
sys.path.insert(0,str(L/'q-machine'));import q_pa_cleanup as cleanup
spec=importlib.util.spec_from_file_location('efa_builder',L/'efa-runtime/efa_pa_driver.py');b=importlib.util.module_from_spec(spec);spec.loader.exec_module(b)
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
source=H/'efa19-identity25.sites.json';assert sha(source)=='f49f470d3d4c00cd00d02760b77f3bdce89cd96edb6512a8f4e64f74eaca3ebc'
rows=json.loads(source.read_text());old=e.s.tree(rows);oldg=e.s.graph_intervals(rows);word=e.flat(old)
mac=dict(b.mac);inc=('CI',1);mac['25']=(mac['21'],((inc,inc),(inc,inc)))
def tup(f):return tuple(tup(x)for x in f)if isinstance(f,list)else f
axes=[tup(f)for f in json.loads((H/'identity25-adapters.json').read_text())['new_schemas']]
order=[10]+list(range(5))+list(range(6,10))+list(range(11,20))
at=99;spans=[]
for i in order:
 for t in b.tokens(axes[i]):
  w=e.flat(mac[t]);assert word[at:at+len(w)]==w
  if t=='E':spans.append((at+len(w)-3,at+len(w)))
  at+=len(w)
assert at==6197
clear=lambda r:(('CD',r),('CC',1))
cd=('CD',1);clips=[('right',(cd,(cd,(cd,clear(6))))),('balanced',((cd,cd),(cd,clear(6))))]
prices=[]
for cname,clip in clips:
 assert e.s.boundary(clip)==(0,0,False)
 for perm in itertools.permutations([3,4,5]):
  for assoc in ['left','right']:
   a,b_,c=map(clear,perm);block=((a,b_),c)if assoc=='left'else(a,(b_,c))
   mid=cleanup.replace_guard(old,6359,6393,block)
   edits={sp:clip for sp in spans};edits[6197,6359]=e.mac['Z']
   new=e.sp.apply_closed_splices(mid,edits)
   rr=e.s.sites(new);gg=e.s.graph_intervals(rr);assert gg==e.s.graph_arithmetic(rr)[0]
   ranges=sorted([(lo,hi,e.sp.size(t))for(lo,hi),t in edits.items()]+[(6359,6393,e.sp.size(block))])
   def remap(i):
    shift=0
    for lo,hi,size in ranges:
     if i<=lo:break
     assert i>=hi,('outside entry',i,lo,hi)
     shift+=size-(hi-lo)
    return i+shift
   cnt=0
   for i in range(len(rows)):
    if any(lo<=i<hi for lo,hi,_ in ranges):continue
    j=remap(i);assert rr[j][1:]==rows[i][1:],(i,j)
    assert gg[j]==[oldg[i][0],[remap(k)for k in oldg[i][1]]],(i,j,gg[j],oldg[i]);cnt+=1
   metric=e.s.metrics(new);bad=ci1_bad_sites(rr)
   prices.append((metric,cname,perm,assoc,new,bad,cnt))
best=min(prices,key=lambda x:(x[0]['dag_nodes'],x[0]['maximum_zero_run'],x[0]['maximum_depth'],x[1:4]))
m,cname,perm,assoc,new,bad,cnt=best;rr=e.s.sites(new)
out=H/'efa19-identity25-clip-equality.sites.json';out.write_bytes(e.s.compact(rr))
r={'status':'CLIPPED_EQUALITY_SOURCE_PRICE','source':str(out),'source_sha256':sha(out),'parent_sha256':sha(source),'old_metrics':e.s.metrics(old),'metrics':m,'equality_tag_spans':spans,'all19_Horn_rows_ASTs_unchanged':True,'term_macros_unchanged':True,'implication_macro_unchanged':True,'outside_word_and_CFG_rows':cnt,'CI1_bad_sites':bad,'clip_layout':cname,'clear_order':perm,'clear_association':assoc,'startup0_path':rr[0][0],'startup50_path':rr[50][0],'direct_halt_target':1,'bridge_removed':True,'scope':'Source price and outside CFG check. Zero-collision proof translation and source contracts remain separate obligations.','all_prices':[{'metric':m,'clip':cn,'order':p,'assoc':a,'bad':z}for m,cn,p,a,t,z,n in prices]}
(H/'clip-equality-price.json').write_text(json.dumps(r,indent=2)+'\n');print(json.dumps({k:v for k,v in r.items()if k not in('all_prices','equality_tag_spans')},indent=2))
