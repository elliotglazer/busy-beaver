"""One precise opening of the sole bad closed fragment in row10-first EFA."""
from pathlib import Path
import sys,json,hashlib,importlib.util,time
sys.dont_write_bytecode=True
HERE=Path(__file__).resolve().parent;L=HERE.parent;OUT=HERE/'row-first'
sys.path.insert(0,str(L/'formula-encoding/pa196-backend'));import baseline as e
from pa_word_dp import optimize
spec=importlib.util.spec_from_file_location('efa_builder',HERE/'efa_pa_driver.py');b=importlib.util.module_from_spec(spec);spec.loader.exec_module(b)
s,sp=e.s,e.sp
screen=json.loads((OUT/'screen.json').read_text());spans=screen['spans'];end=spans[-1][1]
source=Path(screen['source']);tree=s.tree(json.loads(source.read_text()))
i=10;order=[i]+list(range(i))+list(range(i+1,20))+[20]
front=sp.closed_forest(tree,*spans[i])+sp.closed_forest(tree,99,spans[i][0])
candidate=sp.apply_closed_splices(tree,{(99,spans[i][1]):sp.serial(front)})
first_tokens=b.tokens(b.axioms[i]);first_end=99+sum(sp.size(b.mac[t])for t in first_tokens)
rest=sp.closed_forest(candidate,first_end,end)
assert len(rest)==2 and s.metrics(rest[1])['maximum_zero_run']==7
assert all(sp.boundary(c)==(0,0,False) and s.metrics(c)['maximum_zero_run']<=6 for c in rest[1])
mac=dict(b.mac);mac.update(rest_locked=rest[0],bad_left=rest[1][0],bad_right=rest[1][1])
tokens=first_tokens+['rest_locked','bad_left','bad_right'];e.mac=mac
started=time.monotonic();report={'method':'Open only immediate closed children of the bad retained rest fragment','order':order,'opened_span':[2994,6945],'children_lengths':[sp.size(c)for c in rest[1]],'DP_tokens':len(tokens),'before':s.metrics(candidate),'maximum_allowed_DAG':290}
try:
 answer=optimize(candidate,99,end,tokens,width=1,zero_bound=6)
 rr=s.sites(answer);metric=s.metrics(answer)
 assert e.flat(answer)==e.flat(candidate)
 assert s.graph_intervals(rr)==s.graph_intervals(s.sites(candidate))==s.graph_arithmetic(rr)[0]
 report.update(status='EXACT_SOURCE_DP_PASS',after=metric,admissible=metric['maximum_zero_run']<=6 and metric['dag_nodes']<=290)
 p=OUT/'first-10-open-bad-fragment.sites.json';raw=s.compact(rr);p.write_bytes(raw)
 report.update(source=str(p),source_sha256=hashlib.sha256(raw).hexdigest())
except (RuntimeError,ValueError)as ex:report.update(status='BOUNDED_DP_STOP',reason=str(ex),admissible=False)
report['seconds']=time.monotonic()-started
(OUT/'opened-fragment-result.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(report,indent=2),flush=True)
