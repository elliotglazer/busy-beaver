"""One width-one source-word DP per exact conventional full-FOL AS source."""
from pathlib import Path
import sys,json,hashlib,time,datetime
sys.dont_write_bytecode=True
H=Path(__file__).resolve().parent;L=H.parent.parent
sys.path[:0]=[str(L/'q-machine/full-first-order'),str(L/'formula-encoding/pa196-backend')]
import as_baseline as b
import pa_word_dp as dp
from importlib.util import spec_from_file_location,module_from_spec
sys.path.insert(0,str(L/'physical-folds'));from ci1_tail_guard import ci1_bad_sites
R=json.loads((L/'q-machine/full-first-order/as-matrix-report.json').read_text())
results=[];begun=time.monotonic()
for name in('closed','schema-HD'):
 if time.monotonic()-begun>15:results.append({'variant':name,'status':'SKIPPED_TOTAL_TIME_GUARD'});break
 r=R[name];p=Path(r['source']);raw=p.read_bytes();assert hashlib.sha256(raw).hexdigest()==r['source_sha256']
 rows=json.loads(raw);tree=b.s.tree(rows);lo,hi=r['emitter_interval'];dp.e.mac=b.mac
 t=time.monotonic()
 try:new=dp.optimize(tree,lo,hi,r['tokens'],width=1,zero_bound=6)
 except(RuntimeError,ValueError)as ex:results.append({'variant':name,'status':'BOUNDED_DP_NO_OUTPUT','error':str(ex),'seconds':time.monotonic()-t});continue
 rr=b.s.sites(new);assert [x[1:]for x in rr]==[x[1:]for x in rows]
 assert b.s.graph_intervals(rr)==b.s.graph_arithmetic(rr)[0]==b.s.graph_intervals(rows)
 data=b.s.compact(rr);out=H/f'as-matrix-{name}-dp.sites.json';out.write_bytes(data)
 result={'variant':name,'status':'EXACT_WORD_CFG_DP_PASS','parent_sha256':r['source_sha256'],'source':str(out),'source_sha256':hashlib.sha256(data).hexdigest(),'old_metrics':b.s.metrics(tree),'new_metrics':b.s.metrics(new),'emitter_span':[lo,hi],'macro_tokens':len(r['tokens']),'outside_paths_unchanged':rr[:lo]==rows[:lo]and rr[hi:]==rows[hi:],'ci1_bad_sites':ci1_bad_sites(rr),'seconds':time.monotonic()-t}
 results.append(result);print(json.dumps(result),flush=True)
report={'utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'variants':results,'seconds':time.monotonic()-begun,'limits':'Width1,35000interned-nodes and35sec perDP; skip second variant if first consumes>15sec.','scope':'Only association of exact constructor primitive word; formulas unchanged. No allocation or physical state claim.'}
(H/'as-matrix-dp-result.json').write_text(json.dumps(report,indent=2)+'\n')


