from pathlib import Path
from functools import lru_cache
import sys,json,hashlib,collections
HERE=Path(__file__).resolve().parent;sys.path.insert(0,str(HERE.parent/'pa196-backend'));sys.path.insert(0,str(HERE.parent.parent/'physical-folds'))
import baseline as p
from ci1_tail_guard import ci1_bad_sites
raw=(HERE.parent.parent/'q-machine/full-first-order/as-separate.sites.json').read_bytes();assert hashlib.sha256(raw).hexdigest()=='506ea93d64e9d81115c0c08690b1a9a94ad23c394d498436660c1b0b335cd02b';tree=p.s.tree(json.loads(raw));word=p.flat(tree);iw=p.flat(p.mac['I']);oldg=p.s.graph_intervals(p.s.sites(tree))
starts=[i for i in range(len(iw)-3)if iw[i:i+4]==(('CI',1),)*4];assert len(starts)==1;inner=starts[0]
ops=[];i=0
while i<len(word):
 if word[i:i+len(iw)]!=iw:i+=1;continue
 j=i+len(iw)
 while j<len(word)and word[j]==('CI',1):j+=1
 tag=j-i-len(iw);assert tag in range(4);ops.append((i,j,tag));i=j

def repeats(n):
 if n==1:return ('CI',1)
 return repeats(n//2),repeats(n-n//2)

def outside_check(new,edits):
 ng=p.s.graph_intervals(p.s.sites(new));elist=sorted((lo,hi,p.sp.size(t))for(lo,hi),t in edits.items())
 def mapped(i):return i+sum(n-(hi-lo)for lo,hi,n in elist if hi<=i)
 def target(i):
  for lo,hi,n in elist:
   if lo<=i<hi:assert i==lo,('external entry',i,lo,hi)
  return mapped(i)
 count=0
 for i,(effect,ds)in enumerate(oldg):
  if any(lo<=i<hi for lo,hi,n in elist):continue
  assert ng[mapped(i)]==[effect,[target(j)for j in ds]],('outside mismatch',i)
  count+=1
 assert ng==p.s.graph_arithmetic(p.s.sites(new))[0]
 return count

reports=[]
for name,coding in [('I2_M4_Q8_E8',[(2,0),(4,1),(8,3),(8,7)]),('I2_M8_Q4_E8',[(2,0),(8,1),(4,3),(8,5)])]:
 edits={}
 for lo,hi,oldtag in ops:
  factor,tag=coding[oldtag]
  if factor!=4:edits[lo+inner,lo+inner+4]=repeats(factor)
  if tag!=oldtag:
   assert oldtag>0;edits[lo+len(iw),hi]=repeats(tag)
 for lo,hi in edits:p.sp.closed_forest(tree,lo,hi)
 new=p.sp.apply_closed_splices(tree,edits);nr=p.s.sites(new);outside=outside_check(new,edits);data=p.s.compact(nr);out=HERE/(name+'.sites.json');out.write_bytes(data)
 r={'name':name,'source_sha256':hashlib.sha256(data).hexdigest(),'old_source_sha256':hashlib.sha256(raw).hexdigest(),'coding_in_order_I_M_Q_E':coding,'metrics':p.s.metrics(new),'baseline_metrics':p.s.metrics(tree),'outside_CFG_checks':outside,'edited_counter_blocks':len(edits),'CI1_bad_sites':ci1_bad_sites(nr),'constructor_occurrences':dict(collections.Counter(t for _,_,t in ops)),'MP_constructor_included':ops[-1],'scope':'Initial two-codec full-AS source price. All coefficient/tag counters including initial quantified output, six rho8 constructions and MP are recoded. Outside CFG exact. Source arithmetic/calculus elaboration and literal runtime not claimed.'};reports.append(r);print(json.dumps({k:v for k,v in r.items()if k!='CI1_bad_sites'}));print('badCI1',len(r['CI1_bad_sites']))
(HERE/'variable-tags-prices.json').write_text(json.dumps(reports,indent=2)+'\n')
