"""One narrow macro-word reassociation for each fixed-container PA candidate."""
from pathlib import Path
import sys,json,time,hashlib,datetime
sys.dont_write_bytecode=True
H=Path(__file__).resolve().parent;L=H.parent.parent
sys.path[:0]=[str(L/'formula-encoding/pa196-backend'),str(L/'physical-folds')]
import baseline as e
import pa_word_dp as dp
from ci1_tail_guard import ci1_bad_sites
reports=[]
for value,expected in [(0,'6af7ceb9f74eef58c34a1427934041ac9a7ba2a49a49fcbbdcb6b3d42a76d41d'),(1,'2280d843a1bcfdb496ab48af4844867910c2b0d5a70df2822230012b126020bf')]:
 p=L/f'formula-encoding/pa195-fixed-container/pa-fixed-container{value}.sites.json';raw=p.read_bytes();assert hashlib.sha256(raw).hexdigest()==expected
 rows=json.loads(raw);tree=e.s.tree(rows);lo=2746;hi=3557+len(rows)-3812
 forest,_=e.parse(tree,lo,hi);assert len(forest)==1 and forest[0][0]==e.qgate('Z'if value==0 else'F','b','c')
 tokens=[k for k,a,z in e.tokenize(tree,lo,hi)];begun=time.monotonic();dp.e.mac=e.mac
 new=dp.optimize(tree,lo,hi,tokens,width=1,zero_bound=6);rr=e.s.sites(new)
 assert [r[1:]for r in rr]==[r[1:]for r in rows]
 assert e.s.graph_intervals(rr)==e.s.graph_arithmetic(rr)[0]==e.s.graph_intervals(rows)
 out=H/f'fixed{value}-qgate-dp.sites.json';data=e.s.compact(rr);out.write_bytes(data)
 rec={'value':value,'parent_sha256':expected,'source':str(out),'source_sha256':hashlib.sha256(data).hexdigest(),'qgate_span':[lo,hi],'tokens':len(tokens),'old_metrics':e.s.metrics(tree),'new_metrics':e.s.metrics(new),'outside_paths_unchanged':rr[:lo]==rows[:lo]and rr[hi:]==rows[hi:],'CI1_bad_sites':ci1_bad_sites(rr),'seconds':time.monotonic()-begun}
 reports.append(rec);print(json.dumps(rec),flush=True)
(H/'qgate-dp-result.json').write_text(json.dumps({'utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'variants':reports,'scope':'Same fixed-container source word, exact twoCFG and AST checks. No physical allocation.'},indent=2)+'\n')
