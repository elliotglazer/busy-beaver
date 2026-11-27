from pathlib import Path
import sys,json,hashlib
HERE=Path(__file__).resolve().parent;L=HERE.parents[1]
sys.path[:0]=[str(L/'formula-encoding/pa196-backend'),str(L/'physical-folds')]
import baseline as e
from ci1_tail_guard import ci1_bad_sites
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
source=e.HERE/'sites196.json';assert sha(source)=='7204b25d70f0bc6fbc5fbb19d0ccdcb3fa88f9d63fa3610ca0b1c950617d34f9'
old=e.s.tree(json.loads(source.read_text()));rows=e.s.sites(old);og=e.s.graph_intervals(rows)
parsed,_=e.parse(old,2746,3557);assert parsed[0][0]==e.qgate('a','b','c')
spans=[(lo,hi)for k,lo,hi in e.tokenize(old,2746,3557)if k=='a'];assert spans==[(2746,2772)]
lo,hi=spans[0];new=e.sp.apply_closed_splices(old,{(lo,hi):e.mac['F']});nr=e.s.sites(new);ng=e.s.graph_intervals(nr);delta=e.sp.size(e.mac['F'])-(hi-lo)
assert delta==-6 and ng==e.s.graph_arithmetic(nr)[0]
expected=e.flat(old)[:lo]+e.flat(e.mac['F'])+e.flat(old)[hi:];assert e.flat(new)==expected
parsed,_=e.parse(new,2746,3557+delta);assert parsed[0][0]==e.qgate('F','b','c')
def pos(i):
 if lo<=i<hi:assert i==lo;return lo
 return i if i<lo else i+delta
checked=0
for i in list(range(lo))+list(range(hi,len(rows))):
 j=pos(i);assert nr[j][1:]==rows[i][1:]and ng[j]==[og[i][0],[pos(k)for k in og[i][1]]];checked+=1
# Undoing the changed token recovers precisely the old instruction program.
back=e.sp.apply_closed_splices(new,{(lo,lo+20):e.mac['a']})
assert e.flat(back)==e.flat(old) and e.s.graph_intervals(e.s.sites(back))==og
raw=e.s.compact(nr);out=HERE/'pa-fixed-container1.sites.json';out.write_bytes(raw)
r={'status':'EXACT_FIXED_CONTAINER_SOURCE_PRICE','source':str(out),'source_sha256':hashlib.sha256(raw).hexdigest(),'parent_source_sha256':sha(source),'old_metrics':e.s.metrics(old),'new_metrics':e.s.metrics(new),'old_token_span':[lo,hi],'new_token_span':[lo,lo+20],'changed_formula':'Only R(a,b) inside qGate becomes R(1,b), with1 a variable label. Vacuity rows, logical heads and c!=a,b guard unchanged.','exact_qgate_AST_checked':True,'outside_CFG_rows_checked':checked,'back_expansion_word_and_CFG_exact':True,'CI1_bad_sites':ci1_bad_sites(nr),'calibration_status':'All-PA-strength recovery under independent equality_seed audit; source price alone is not that proof.'}
(HERE/'source-price1.json').write_text(json.dumps(r,indent=2)+'\n');print(json.dumps(r,indent=2))
