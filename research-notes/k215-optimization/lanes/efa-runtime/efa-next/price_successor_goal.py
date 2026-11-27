from pathlib import Path
import sys,json,hashlib,importlib.util
sys.dont_write_bytecode=True
H=Path(__file__).resolve().parent;L=H.parents[1]
sys.path.insert(0,str(L/'formula-encoding/pa196-backend'));import baseline as e
sys.path.insert(0,str(L/'physical-folds'));from ci1_tail_guard import ci1_bad_sites
spec=importlib.util.spec_from_file_location('efa_builder',L/'efa-runtime/efa_pa_driver.py');b=importlib.util.module_from_spec(spec);spec.loader.exec_module(b)
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
source=H/'efa19-identity25.sites.json';assert sha(source)=='f49f470d3d4c00cd00d02760b77f3bdce89cd96edb6512a8f4e64f74eaca3ebc'
rows=json.loads(source.read_text());old=e.s.tree(rows);word=e.flat(old);oldg=e.s.graph_intervals(rows)
mac=dict(b.mac);inc=('CI',1);mac['25']=(mac['21'],((inc,inc),(inc,inc)))
def tup(f):return tuple(tup(x)for x in f)if isinstance(f,list)else f
axes=[tup(f)for f in json.loads((H/'identity25-adapters.json').read_text())['new_schemas']]+[tup(b.bridge)]
order=[10]+list(range(5))+list(range(6,10))+list(range(11,20))
at=99
for i in order:
 w=sum((e.flat(mac[t])for t in b.tokens(axes[i])),());assert word[at:at+len(w)]==w;at+=len(w)
bridge_lo=at;oldbridge=axes[20];newbridge=('I',('E','0','1'),'1')
bridge_hi=bridge_lo+sum(e.sp.size(mac[t])for t in b.tokens(oldbridge))
lo=bridge_lo+e.sp.size(mac['0']);hi=lo+sum(e.sp.size(mac[t])for t in ['1','0','C'])
assert word[lo:hi]==sum((e.flat(mac[t])for t in ['1','0','C']),())
new=e.sp.apply_closed_splices(old,{(lo,hi):mac['1']});rr=e.s.sites(new);gg=e.s.graph_intervals(rr);delta=len(rr)-len(rows)
canonical=e.sp.apply_closed_splices(old,{(bridge_lo,bridge_hi):e.sp.serial([mac[t]for t in b.tokens(newbridge)])})
assert e.flat(new)==e.flat(canonical)
assert gg==e.s.graph_intervals(e.s.sites(canonical))==e.s.graph_arithmetic(rr)[0]
def remap(i):
 if i<=lo:return i
 assert i>=hi,('outside target inside changed closed expression',i)
 return i+delta
count=0
for i in list(range(lo))+list(range(hi,len(rows))):
 j=remap(i);assert rr[j][1:]==rows[i][1:];assert gg[j]==[oldg[i][0],[remap(k)for k in oldg[i][1]]];count+=1
out=H/'efa19-identity25-successor-goal.sites.json';out.write_bytes(e.s.compact(rr))
r={'status':'SHORTER_CONTRADICTION_SOURCE_PRICE','source':str(out),'source_sha256':sha(out),'parent_sha256':sha(source),'old_metrics':e.s.metrics(old),'metrics':e.s.metrics(new),'changed_span':[lo,hi],'changed_bridge_span':[bridge_lo,bridge_hi],'new_target':b.enc(newbridge[1],{},True),'new_bridge':b.enc(newbridge,{},True),'all19_Horn_rows_unchanged':True,'outside_word_and_CFG_rows':count,'CI1_bad_sites':ci1_bad_sites(rr),'startup0_path':rr[0][0],'startup50_path':rr[50][0],'source_constructor_word_and_CFG':True,'goal_adapter_sha256':sha(H/'successor-goal-adapter.json')}
(H/'successor-goal-price.json').write_text(json.dumps(r,indent=2)+'\n');print(json.dumps(r,indent=2))
