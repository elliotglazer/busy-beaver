from pathlib import Path
import sys,json,hashlib
HERE=Path(__file__).resolve().parent;L=HERE.parents[1]
sys.path[:0]=[str(L/'formula-encoding/pa196-backend'),str(L/'pra-machine'),str(L/'physical-folds')]
import baseline as e
from k_direct_q31 import direct as q31,rename
from ci1_tail_guard import ci1_bad_sites
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
source=L/'formula-encoding/pa196-backend/sites196.json';assert sha(source)=='7204b25d70f0bc6fbc5fbb19d0ccdcb3fa88f9d63fa3610ca0b1c950617d34f9'
tree=e.s.tree(json.loads(source.read_text()));rows=e.s.sites(tree);cfg=e.s.graph_intervals(rows)
tokens=e.tokenize(tree,503,3658);spans=[]
for j,(k,lo,hi)in enumerate(tokens):
 if k=='Q':
  name,start,end=tokens[j-1];assert name in'abc' and end==lo and hi-start==55
  assert e.flat(tree)[start:hi]==e.flat(e.sp.serial([e.mac[name],e.mac['Q']]))
  spans.append((start,hi,name))
for name,lo,hi in tokens:
 local=e.s.graph_intervals(e.s.sites(e.sp.serial([e.mac[name],('CH',None)])))
 assert len(local)==hi-lo+1
 for j,(op,ds)in enumerate(local[:-1]):assert cfg[lo+j]==[op,[lo+d for d in ds]]
assert all(d==503 for i,(_,ds)in enumerate(cfg)if not 503<=i<3658 for d in ds if 503<=d<3658)
def q28(i):return e.sp.serial([e.N['node37'],rename(e.mac['La'],{5:i,6:7}),e.N['node64'],('CI',1),('CI',1)])
reports=[]
for name,make in [('Q31',q31),('Q28',q28)]:
 length=e.sp.size(make(3));delta=55-length
 edits={(lo,hi):make({'a':5,'b':4,'c':3}[k])for lo,hi,k in spans}
 new=e.sp.apply_closed_splices(tree,edits);nr=e.s.sites(new);ng=e.s.graph_intervals(nr);assert ng==e.s.graph_arithmetic(nr)[0]
 def at(i):return i-delta*sum(hi<=i for lo,hi,k in spans)
 count=0
 for i,(op,ds)in enumerate(cfg):
  if any(lo<=i<hi for lo,hi,k in spans):continue
  for d in ds:
   for lo,hi,k in spans:
    if lo<=d<hi:assert d==lo
  assert ng[at(i)]==[op,[at(d)for d in ds]];count+=1
 back=e.sp.apply_closed_splices(new,{(at(lo),at(lo)+length):e.sp.serial([e.mac[k],e.mac['Q']])for lo,hi,k in spans})
 assert e.flat(back)==e.flat(tree)and e.s.graph_intervals(e.s.sites(back))==cfg
 raw=e.s.compact(nr);file=HERE/f'pa196-{name.lower()}.sites.json';file.write_bytes(raw)
 r={'name':name,'source_sha256':hashlib.sha256(raw).hexdigest(),'baseline_sha256':sha(source),'old_metrics':e.s.metrics(tree),'new_metrics':e.s.metrics(new),'macro_replacements':len(spans),'spans':spans,'unchanged_CFG_rows':count,'back_expansion_word_and_CFG_exact':True,'clean_scratch_contract_composition_checked':True,'CI1_bad_sites':ci1_bad_sites(nr),'scope':'Original PA196 formula-constructor sequence only, same numerical Q constructor and all other registers preserved with clean6/7. Source price only; no literal-state or kernel claim.'}
 reports.append(r);print(json.dumps({k:v for k,v in r.items()if k not in('spans','CI1_bad_sites')},indent=2));print('CI1_bad_count',len(r['CI1_bad_sites']))
(HERE/'direct-q-prices.json').write_text(json.dumps(reports,indent=2)+'\n')
