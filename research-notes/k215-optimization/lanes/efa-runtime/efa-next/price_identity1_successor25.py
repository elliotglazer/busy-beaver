from pathlib import Path
import sys,json,hashlib,importlib.util
sys.dont_write_bytecode=True
H=Path(__file__).resolve().parent;L=H.parents[1]
sys.path.insert(0,str(L/'formula-encoding/pa196-backend'));import baseline as e
sys.path.insert(0,str(L/'physical-folds'));from ci1_tail_guard import ci1_bad_sites
spec=importlib.util.spec_from_file_location('efa_builder',L/'efa-runtime/efa_pa_driver.py');b=importlib.util.module_from_spec(spec);spec.loader.exec_module(b)
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
source=H/'efa19-identity25.sites.json';assert sha(source)=='f49f470d3d4c00cd00d02760b77f3bdce89cd96edb6512a8f4e64f74eaca3ebc'
old=e.s.tree(json.loads(source.read_text()));word=e.flat(old);order=[10]+list(range(5))+list(range(6,10))+list(range(11,20))+[20]
mac=dict(b.mac);four=((('CI',1),('CI',1)),(('CI',1),('CI',1)));mac['25']=(mac['21'],four)
def tup(f):return tuple(tup(x)for x in f)if isinstance(f,list)else f
axes=[tup(f)for f in json.loads((H/'identity25-adapters.json').read_text())['new_schemas']]+[tup(b.bridge)]
def recode(t,mode='formula'):
 if isinstance(t,str):return {'1':'25','25':'1'}.get(t,t)if mode=='term'else t
 op,a,c=t;child='term'if mode=='term'or op=='E'else'formula';return(op,recode(a,child),recode(c,child))
newaxes=[recode(f)for f in axes];assert[recode(f)for f in newaxes]==axes
edits={};details=[]
def walk(t,at,mode='formula'):
 if isinstance(t,str):
  end=at+e.sp.size(mac[t])
  if mode=='term'and t in('1','25'):
   new={'1':'25','25':'1'}[t];edits[at,end]=mac[new];details.append({'span':[at,end],'old_term_atom':t,'new_term_atom':new})
  return end
 child='term'if mode=='term'or t[0]=='E'else'formula';at=walk(t[1],at,child);at=walk(t[2],at,child);return at+e.sp.size(mac[t[0]])
at=99
for i in order:
 ts=b.tokens(axes[i]);w=sum((e.flat(mac[t])for t in ts),());assert word[at:at+len(w)]==w;end=walk(axes[i],at);assert end==at+len(w);at=end
new=e.sp.apply_closed_splices(old,edits);rows=e.s.sites(new);canonical=e.sp.apply_closed_splices(old,{(99,at):e.sp.serial([mac[t]for i in order for t in b.tokens(newaxes[i])])})
assert e.flat(new)==e.flat(canonical)
assert e.s.graph_intervals(rows)==e.s.graph_intervals(e.s.sites(canonical))==e.s.graph_arithmetic(rows)[0]
delta=len(rows)-len(e.s.sites(old));assert e.flat(new)[:99]==word[:99]and e.flat(new)[at+delta:]==word[at:]
path=H/'efa19-identity1-successor25.sites.json';path.write_bytes(e.s.compact(rows))
r={'status':'BIJECTIVE_ATOMIC_TERM_RECODING_SOURCE_PRICE','source':str(path),'source_sha256':sha(path),'parent_sha256':sha(source),'old_metrics':e.s.metrics(old),'metrics':e.s.metrics(new),'term_atom_swaps':details,'formula_false_fixed':True,'new_target':b.enc(newaxes[20][1],{},True),'new_bridge':b.enc(newaxes[20],{},True),'CI1_bad_sites':ci1_bad_sites(rows),'exact_recoded_schema_word_and_CFG':True,'literal_AST_involution':True,'unchanged_nonemitter_word':True,'startup0_path':rows[0][0],'startup50_path':rows[50][0],'calibration_sha256':sha(H/'identity1-successor25-calibration.txt')}
(H/'identity1-successor25-price.json').write_text(json.dumps(r,indent=2)+'\n');print(json.dumps({k:v for k,v in r.items()if k!='term_atom_swaps'},indent=2))
