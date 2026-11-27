from pathlib import Path
import sys,json,hashlib,time
HERE=Path(__file__).resolve().parent;L=HERE.parents[1]
sys.path[:0]=[str(L/'formula-encoding/pa196-backend'),str(L/'physical-folds')]
import baseline as e
from ci1_tail_guard import ci1_bad_sites
spans=[(3,1085,1381),(4,1381,1677),(6,1908,2258)]
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
source=e.HERE/'sites196.json';assert sha(source)=='7204b25d70f0bc6fbc5fbb19d0ccdcb3fa88f9d63fa3610ca0b1c950617d34f9'
old=e.s.tree(json.loads(source.read_text()));oldrows=e.s.sites(old);og=e.s.graph_intervals(oldrows)
def balanced(items):
 if len(items)==1:return items[0]
 m=len(items)//2;return balanced(items[:m]),balanced(items[m:])
def swap(f):
 assert f[0]=='I'and f[2][0]=='I';return e.I(f[2][1],e.I(f[1],f[2][2]))
heads={}
for h,lo,hi in spans:
 ast,_=e.parse(old,lo,hi);assert len(ast)==1;f=ast[0][0];target=swap(f);tokens=e.postfix(target)
 assert len(e.flat(balanced([e.mac[t]for t in tokens])))==hi-lo
 heads[h]={'old':f,'target':target,'tokens':tokens,'span':[lo,hi]}
reports=[]
for mask in range(8):
 edits={(lo,hi):balanced([e.mac[t]for t in heads[h]['tokens']])for j,(h,lo,hi)in enumerate(spans)if mask>>j&1}
 new=e.sp.apply_closed_splices(old,edits)if edits else old;nr=e.s.sites(new);ng=e.s.graph_intervals(nr)
 assert len(nr)==len(oldrows) and ng==e.s.graph_arithmetic(nr)[0]
 for j,(h,lo,hi)in enumerate(spans):
  ast,_=e.parse(new,lo,hi);assert len(ast)==1 and ast[0][0]==heads[h]['target'if mask>>j&1 else'old']
 checked=0
 for i in range(len(nr)):
  if any(lo<=i<hi for lo,hi in edits):continue
  assert nr[i][1:]==oldrows[i][1:]and ng[i]==og[i];checked+=1
 outside_paths=all(nr[i][0]==oldrows[i][0]for i in range(len(nr))if not any(lo<=i<hi for lo,hi in edits))
 raw=e.s.compact(nr);file=HERE/f'exchange-mask{mask}.sites.json'
 if mask:file.write_bytes(raw)
 else:file=source
 reports.append({'mask':mask,'swapped_heads':[h for j,(h,lo,hi)in enumerate(spans)if mask>>j&1],'source':str(file),'source_sha256':hashlib.sha256(raw).hexdigest(),'metrics':e.s.metrics(new),'exact_AST':True,'outside_instruction_CFG_rows':checked,'outside_paths_unchanged':outside_paths,'CI1_bad_sites':ci1_bad_sites(nr)})
print(json.dumps([{k:r[k]for k in('mask','swapped_heads','metrics','outside_paths_unchanged')}for r in reports],indent=2))
(HERE/'exchange-price-result.json').write_text(json.dumps({'status':'BOUNDED_EIGHT_EXCHANGE_PRICES','baseline_sha256':sha(source),'heads':heads,'results':reports,'prior_search_note':'Previous semantic head exchanges targeted modified K214 sources; original PA196 had only exact-word layout and native-fold probes.','scope':'Exact formula/head/source-CFG pricing, no new machine or proof claim. Classical antecedent-exchange adapter is independent.'},indent=2)+'\n')
