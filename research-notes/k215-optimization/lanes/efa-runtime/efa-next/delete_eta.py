from pathlib import Path
import sys,json,hashlib,importlib.util
sys.dont_write_bytecode=True
H=Path(__file__).resolve().parent;L=H.parents[1]
sys.path.insert(0,str(L/'formula-encoding/pa196-backend'));import baseline as e
sys.path.insert(0,str(L/'physical-folds'));from ci1_tail_guard import ci1_bad_sites
spec=importlib.util.spec_from_file_location('efa_builder',L/'efa-runtime/efa_pa_driver.py');b=importlib.util.module_from_spec(spec);spec.loader.exec_module(b)
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
source=L/'efa-runtime/row-first/first-10-open-bad-fragment.sites.json'
assert sha(source)=='4ba97fe587cc2e52759f8763a62d4fa7b5b6433758e1c230d72c04a2bf11566b'
old=e.s.tree(json.loads(source.read_text()));rows=e.s.sites(old);word=e.flat(old);oldg=e.s.graph_intervals(rows)
# Uniform symbolic five-line derivation of frozen row5 from3,4,18.
def tuplify(f):return tuple(tuplify(t) for t in f)if isinstance(f,list)else f
axes=[tuplify(f) for f in b.axes]
def sub(f,env):return env.get(f,f)if isinstance(f,str)else(f[0],sub(f[1],env),sub(f[2],env))
C=lambda x,y:('C',x,y);P=lambda x,y:('P',x,y)
a='a';left=C('5',a);right=C('9',a);q=P(left,right)
proof=[{'rule':'AX','schema':3,'env':{'a':left,'b':right}}, {'rule':'AX','schema':4,'env':{'a':left,'b':right}}, {'rule':'AX','schema':18,'env':{'a':q,'b':a}}, {'rule':'MP','major':2,'minor':0}, {'rule':'MP','major':3,'minor':1}]
out=[]
for r in proof:
 if r['rule']=='AX':f=sub(axes[r['schema']],r['env']);assert r['schema']!=5
 else:
  major=out[r['major']];assert major[0]=='I' and major[1]==out[r['minor']];f=major[2]
 out.append(f)
assert out[-1]==axes[5]
(H/'eta-proof.json').write_text(json.dumps({'status':'UNIFORM_SYMBOLIC_DERIVATION_PASS','deleted_schema':5,'retained_schemas_used':[3,4,18],'proof':proof,'formulas':out,'conclusion':axes[5],'numeric_specialization':'Constructor-homomorphic specialization to every raw numeric a; C(0,0)=0 is preserved.'},indent=2)+'\n')
order=[10]+list(range(10))+list(range(11,20))+[20];at=99;spans={}
for j in order:
 ts=b.tokens(b.axioms[j]);w=sum((e.flat(b.mac[t])for t in ts),());spans[j]=(at,at+len(w));assert word[at:at+len(w)]==w;at+=len(w)
lo,hi=spans[5];assert len(e.sp.closed_forest(old,lo,hi))>0
new=e.sp.apply_closed_splices(old,{(lo,hi):None});newrows=e.s.sites(new);g=e.s.graph_intervals(newrows);delta=hi-lo
assert e.flat(new)==word[:lo]+word[hi:]
assert g==e.s.graph_arithmetic(newrows)[0]
def remap(i):
 if i<=lo:return i
 assert i>=hi,('Outside entry into deleted schema',i)
 return i-delta
checks=0
for i in list(range(lo))+list(range(hi,len(rows))):
 j=remap(i);assert newrows[j][1:]==rows[i][1:];assert g[j]==[oldg[i][0],[remap(k)for k in oldg[i][1]]];checks+=1
neworder=[i for i in order if i!=5]
canonical=e.sp.apply_closed_splices(old,{(99,at):e.sp.serial([b.mac[t]for j in neworder for t in b.tokens(b.axioms[j])])})
assert e.flat(new)==e.flat(canonical) and g==e.s.graph_intervals(e.s.sites(canonical))
raw=e.s.compact(newrows);path=H/'efa19-no-eta.sites.json';path.write_bytes(raw)
r={'status':'EXACT_SOURCE_PRICE_WITH_DERIVED_ROW_DELETION','baseline':str(source),'baseline_sha256':sha(source),'source':str(path),'source_sha256':sha(path),'proof_sha256':sha(H/'eta-proof.json'),'deleted_old_schema':5,'deleted_span':[lo,hi],'old_metrics':e.s.metrics(old),'metrics':e.s.metrics(new),'CI1_bad_sites':ci1_bad_sites(newrows),'remaining_old_schema_order':neworder,'outside_word_and_CFG_rows_checked':checks,'stack_heads':20,'startup0_path':newrows[0][0],'startup50_path':newrows[50][0],'scope':'Source price only; no native allocation/runtime and no new kernel proof.'}
(H/'no-eta-price.json').write_text(json.dumps(r,indent=2)+'\n');print(json.dumps(r,indent=2))
