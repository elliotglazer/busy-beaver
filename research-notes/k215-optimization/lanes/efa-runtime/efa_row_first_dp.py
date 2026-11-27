"""Two bounded whole-emitter DPs exposing only each new leading row."""
from pathlib import Path
import sys,json,hashlib,importlib.util,time
sys.dont_write_bytecode=True
HERE=Path(__file__).resolve().parent;L=HERE.parent;OUT=HERE/'row-first'
sys.path.insert(0,str(L/'formula-encoding/pa196-backend'))
import baseline as e
from pa_word_dp import optimize
spec=importlib.util.spec_from_file_location('efa_builder',HERE/'efa_pa_driver.py');b=importlib.util.module_from_spec(spec);spec.loader.exec_module(b)
s,sp=e.s,e.sp
report=json.loads((OUT/'screen.json').read_text())
source=Path(report['source']);tree=s.tree(json.loads(source.read_text()));spans=report['spans'];end=spans[-1][1]
results=[]
for i in(11,10):
 order=[i]+list(range(i))+list(range(i+1,20))+[20]
 front=sp.closed_forest(tree,*spans[i])+sp.closed_forest(tree,99,spans[i][0])
 candidate=sp.apply_closed_splices(tree,{(99,spans[i][1]):sp.serial(front)})
 first_tokens=b.tokens(b.axioms[i]);first_end=99+sum(sp.size(b.mac[t])for t in first_tokens)
 rest=sp.closed_forest(candidate,first_end,end)
 macros=dict(b.mac)
 for j,fragment in enumerate(rest):macros['remaining_'+str(j)]=fragment
 tokens=first_tokens+['remaining_'+str(j)for j in range(len(rest))]
 e.mac=macros;started=time.monotonic()
 row={'first_row':i,'order':order,'DP_tokens':len(tokens),'leading_formula_tokens':len(first_tokens),'retained_rest_fragments':len(rest),'before':s.metrics(candidate)}
 try:
  answer=optimize(candidate,99,end,tokens,width=1,zero_bound=6)
  assert e.flat(answer)==e.flat(candidate)
  rr=s.sites(answer)
  assert s.graph_intervals(rr)==s.graph_intervals(s.sites(candidate))==s.graph_arithmetic(rr)[0]
  row['status']='EXACT_SOURCE_DP_PASS';row['after']=s.metrics(answer)
  output=OUT/('first-'+str(i)+'-dp.sites.json');raw=s.compact(rr);output.write_bytes(raw)
  row.update(source=str(output),source_sha256=hashlib.sha256(raw).hexdigest())
 except (RuntimeError,ValueError)as ex:row.update(status='BOUNDED_DP_STOP',reason=str(ex))
 row['seconds']=time.monotonic()-started;results.append(row);print(json.dumps(row),flush=True)
(OUT/'two-dp-results.json').write_text(json.dumps(results,indent=2)+'\n')
