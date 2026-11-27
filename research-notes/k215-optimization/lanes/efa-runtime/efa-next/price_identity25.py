from pathlib import Path
import sys,json,hashlib,importlib.util
sys.dont_write_bytecode=True
H=Path(__file__).resolve().parent;L=H.parents[1]
sys.path.insert(0,str(L/'formula-encoding/pa196-backend'));import baseline as e
sys.path.insert(0,str(L/'physical-folds'));from ci1_tail_guard import ci1_bad_sites
spec=importlib.util.spec_from_file_location('efa_builder',L/'efa-runtime/efa_pa_driver.py');b=importlib.util.module_from_spec(spec);spec.loader.exec_module(b)
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
source=H/'efa19-no-eta.sites.json';assert sha(source)=='d0e1bc3b0e0c6c28a8a2ec7b6aff0509e0050ab9c0ea6ec511ff2accaa186b60'
old=e.s.tree(json.loads(source.read_text()));word=e.flat(old);order=[10]+list(range(5))+list(range(6,10))+list(range(11,20))+[20]
oldI=('P','5','9');mac=dict(b.mac);four=((('CI',1),('CI',1)),(('CI',1),('CI',1)));mac['25']=(mac['21'],four)
def tup(f):return tuple(tup(x)for x in f)if isinstance(f,list)else f
axes=[tup(f)for f in b.axioms]
def replace(f):
 if f==oldI:return '25'
 if isinstance(f,str):return f
 return(f[0],replace(f[1]),replace(f[2]))
newaxes=list(map(replace,axes));edits={};spans=[]
def walk(f,at):
 if f==oldI:
  z=at+sum(e.sp.size(mac[t])for t in b.tokens(f));edits[at,z]=mac['25'];spans.append([at,z]);return z
 if isinstance(f,str):return at+e.sp.size(mac[f])
 at=walk(f[1],at);at=walk(f[2],at);return at+e.sp.size(mac[f[0]])
at=99
for i in order:
 ts=b.tokens(axes[i]);w=sum((e.flat(mac[t])for t in ts),());assert word[at:at+len(w)]==w
 end=walk(axes[i],at);assert end==at+len(w);at=end
new=e.sp.apply_closed_splices(old,edits);rows=e.s.sites(new);canonical=e.sp.apply_closed_splices(old,{(99,at):e.sp.serial([mac[t]for i in order for t in b.tokens(newaxes[i])])})
assert e.flat(new)==e.flat(canonical)
assert e.s.graph_intervals(rows)==e.s.graph_intervals(e.s.sites(canonical))==e.s.graph_arithmetic(rows)[0]
# Original guarded bridge and all nonemitter instructions are identical after position translation.
delta=len(rows)-len(e.s.sites(old));assert e.flat(new)[:99]==word[:99]and e.flat(new)[at+delta:]==word[at:]
path=H/'efa19-identity25.sites.json';path.write_bytes(e.s.compact(rows))
r={'status':'PRIMITIVE_IDENTITY_SOURCE_PRICE','source':str(path),'source_sha256':sha(path),'parent_sha256':sha(source),'old_metrics':e.s.metrics(old),'metrics':e.s.metrics(new),'replaced_literal_I_spans':spans,'constant_code':25,'constant_disjointness':{'old_atoms':[0,1,5,9,13,17,21],'composite_residues':[0,2,3],'J_residue':1},'constant_macro':'retained push21 followed by four increments','CI1_bad_sites':ci1_bad_sites(rows),'exact_new_schema_word_and_CFG':True,'unchanged_nonemitter_word':True,'startup0_path':rows[0][0],'startup50_path':rows[50][0],'adapter_sha256':sha(H/'identity25-adapters.json'),'calibration_sha256':sha(H/'identity25-calibration.txt'),'scope':'Source price only, no native allocation or runtime yet.'}
(H/'identity25-price.json').write_text(json.dumps(r,indent=2)+'\n');print(json.dumps(r,indent=2))
