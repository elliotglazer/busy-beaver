"""One direct-Q source price; exact old source recovered by macro expansion."""
from pathlib import Path
import sys,json,hashlib,datetime
sys.dont_write_bytecode=True
H=Path(__file__).resolve().parent;L=H.parent;O=H/'direct-quantifier28';O.mkdir(exist_ok=True)
sys.path[:0]=[str(L/'formula-encoding/pa196-backend'),str(L/'pra-machine')]
import baseline as e
from k_direct_q31 import rename,run,state,pair
import itertools
def direct(i):
 assert i in(3,4,5)
 return e.sp.serial([e.N['node37'],rename(e.mac['La'],{5:i,6:7}),e.N['node64'],('CI',1),('CI',1)])
case_count=0
for i,k in((3,'c'),(4,'b'),(5,'a')):
 newmacro=direct(i);assert e.sp.size(newmacro)==28
 for body,binder,stack in itertools.product(range(6),range(6),(0,1,7)):
  before=state(body,binder,i,stack);want=dict(before);want[1]=4*pair(body,binder)+2
  after,_=run(newmacro,before);assert after==want
  case_count+=1
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
base=L/'formula-encoding/pa196-backend/pa-round2-0-0-h5swap.json'
assert sha(base)=='cb95a219e1f4fd9fbd620fd1667312ef31975c24457adf23a01c45fa86aee8bb'
tree=e.s.tree(json.loads(base.read_text()));ro=e.s.sites(tree);go=e.s.graph_intervals(ro)
tokens=e.tokenize(tree,503,4209);assert all(k in {'a','b','c','F','Z','I','Q','R','E'} for k,lo,hi in tokens)
spans=[]
for ix,(k,lo,hi) in enumerate(tokens):
 if k=='Q':
  name,start,prior_end=tokens[ix-1];assert name in 'abc' and prior_end==lo
  assert hi-start==55 and e.flat(tree)[start:hi]==e.flat(e.sp.serial([e.mac[name],e.mac['Q']]))
  spans.append((start,hi,name))
assert all(b<=c for (_,b,_),(c,_,_)in zip(spans,spans[1:]))
new=e.sp.apply_closed_splices(tree,{(lo,hi):direct({'a':5,'b':4,'c':3}[k]) for lo,hi,k in spans})
rn=e.s.sites(new);gn=e.s.graph_intervals(rn);assert gn==e.s.graph_arithmetic(rn)[0]
def mapped(i):return i-27*sum(hi<=i for lo,hi,k in spans)
checked=0
for i,(op,ds) in enumerate(go):
 if any(lo<=i<hi for lo,hi,k in spans):continue
 for d in ds:
  for lo,hi,k in spans:
   if lo<=d<hi:assert d==lo,('interior macro entry',i,d,lo,hi)
 assert gn[mapped(i)]==[op,[mapped(d)for d in ds]],i
 checked+=1
back=e.sp.apply_closed_splices(new,{(mapped(lo),mapped(lo)+28):e.sp.serial([e.mac[k],e.mac['Q']])for lo,hi,k in spans})
assert e.flat(back)==e.flat(tree) and e.s.graph_intervals(e.s.sites(back))==go
# Each primitive constructor must retain its original single-entry/single-exit CFG;
# this lets the published clean-scratch AXMacro contract compose along the token list.
contracts=[]
for k,lo,hi in tokens:
 one=e.sp.serial([e.mac[k],('CH',None)]);local=e.s.graph_intervals(e.s.sites(one))
 assert len(local)==hi-lo+1
 for j,(op,ds)in enumerate(local[:-1]):assert go[lo+j]==[op,[lo+d for d in ds]],(k,lo,j)
 contracts.append({'name':k,'lo':lo,'hi':hi,'clean_scratch_entry_and_exit':True})
# The whole changed emitter is reached only at its first constructor.
entries=[(i,d)for i,(_,ds)in enumerate(go)if not 503<=i<4209 for d in ds if 503<=d<4209]
assert all(d==503 for i,d in entries),entries
raw=e.s.compact(rn);file=O/'k-direct-q28.sites.json';file.write_bytes(raw)
sys.path.insert(0,str(L/'physical-folds'));from ci1_tail_guard import ci1_bad_sites
r={'utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'status':'SOURCE_MACRO_EXPANSION_CHECKS_PASS','base':str(base),'base_sha256':sha(base),'source':str(file),'source_sha256':sha(file),'old_metrics':e.s.metrics(tree),'new_metrics':e.s.metrics(new),'macro_full_register_cases':case_count,'quantifier_replacements':len(spans),'old_spans':spans,'unchanged_CFG_rows':checked,'back_expansion_word_and_CFG_exact':True,'emitter_incoming_edges':entries,'constructor_contracts':contracts,'scratch_argument':'The unchanged AX prefix enters the constructor sequence in AXMacro.registers (6=7=0); every original exact bound constructor preserves that invariant. Replacements use only binder registers3/4/5, consume no stack, and preserve6=7=0 by the independently reviewed Q28 contract. No CFG edge enters an interior constructor.','macro_diagnostic':str(L/'pra-machine/k-direct-q31-result.json'),'macro_diagnostic_sha256':sha(L/'pra-machine/k-direct-q31-result.json'),'ci1_bad_sites':ci1_bad_sites(rn),'scope':'Source price and exact CFG/macro back-expansion only. New macro needs its uniform contract; no physical allocation or kernel theorem claimed.'}
(O/'result.json').write_text(json.dumps(r,indent=2)+'\n')
print(json.dumps({k:v for k,v in r.items()if k not in('constructor_contracts','old_spans','scratch_argument')}))


