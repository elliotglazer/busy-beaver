"""At most20 deterministic move-to-front EFA Horn-row arrangements."""
from pathlib import Path
import sys,json,hashlib,importlib.util,time
sys.dont_write_bytecode=True
HERE=Path(__file__).resolve().parent;L=HERE.parent;OUT=HERE/'row-first';OUT.mkdir(exist_ok=True)
sys.path.insert(0,str(L/'formula-encoding/pa196-backend'))
import baseline as e
spec=importlib.util.spec_from_file_location('efa_builder',HERE/'efa_pa_driver.py');b=importlib.util.module_from_spec(spec);spec.loader.exec_module(b)
s,sp=e.s,e.sp
source=L/'emitter-sharing/horn-rho-deletion/efa-readers-only-local.sites.json'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
assert sha(source)=='da2ed7466a381f0d4aeea8630b7552d0dfcd6e3c96cff11522aeabfe482823bc'
rows=json.loads(source.read_text());tree=s.tree(rows);word=e.flat(tree)
spans=[];lo=99
for f in b.axioms:
 ts=b.tokens(f);hi=lo+sum(len(e.flat(b.mac[t]))for t in ts)
 assert word[lo:hi]==sum((e.flat(b.mac[t])for t in ts),())
 spans.append((lo,hi));lo=hi
end=lo
assert len(spans)==21 and spans[-1][1]==3658+len(rows)-len(e.rows)
fragments=[sp.closed_forest(tree,a,z)for a,z in spans]
results=[];candidates={};started=time.monotonic()
for i in range(20):
 order=[i]+list(range(i))+list(range(i+1,20))+[20]
 if i==0:candidate=tree
 else:
  front=fragments[i]+sp.closed_forest(tree,99,spans[i][0])
  candidate=sp.apply_closed_splices(tree,{(99,spans[i][1]):sp.serial(front)})
 rr=s.sites(candidate)
 expected_word=word[:99]+sum((word[a:z]for j in order for a,z in [spans[j]]),())+word[end:]
 assert e.flat(candidate)==expected_word
 # Independent canonical sequencing of the exact unchanged row macro words.
 ts=[t for j in order for t in b.tokens(b.axioms[j])]
 canonical=sp.apply_closed_splices(tree,{(99,end):sp.serial([b.mac[t]for t in ts])})
 assert s.graph_intervals(rr)==s.graph_intervals(s.sites(canonical))==s.graph_arithmetic(rr)[0]
 metrics=s.metrics(candidate)
 result={'first_row':i,'order':order,'metrics':metrics,'exact_word_and_CFG':True}
 results.append(result);candidates[i]=candidate
 print(json.dumps(result),flush=True)
ranked=sorted(results,key=lambda r:(r['metrics']['maximum_zero_run']>6,r['metrics']['dag_nodes'],r['metrics']['maximum_zero_run'],r['metrics']['maximum_depth']))
for r in ranked[:2]:
 p=OUT/('first-'+str(r['first_row'])+'.sites.json');p.write_bytes(s.compact(s.sites(candidates[r['first_row']])))
 r.update(source=str(p),source_sha256=sha(p))
report={'status':'DETERMINISTIC20_SOURCE_SCREEN_COMPLETE','source':str(source),'source_sha256':sha(source),'baseline_metrics':s.metrics(tree),'spans':spans,'results':results,'top2_first_rows':[r['first_row']for r in ranked[:2]],'seconds':time.monotonic()-started,'scope':'Exactly20 move-to-front arrangements, preserving all20 schemas and guarded bridge. No physical allocation; no random rotations.'}
(OUT/'screen.json').write_text(json.dumps(report,indent=2)+'\n')
print('TOP2',json.dumps(ranked[:2]),flush=True)
