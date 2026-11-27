"""Bounded antecedent exchange on the two transport heads of full-Q CADJ."""
from pathlib import Path
import json,hashlib,time
import price_adjunction as base
from pa_word_dp import optimize
b=base.b;e=b.pa;H=base.HERE
spans={3:(1085,1381),4:(1381,1677)}
results=[]
for variant in ['computed-binders','column']:
 src=H/('cadj-'+variant+'.sites.json');original=e.s.tree(json.loads(src.read_text()));oldrows=e.s.sites(original);oldcfg=e.s.graph_intervals(oldrows)
 for head,(lo,hi)in spans.items():
  ff,_=e.parse(original,lo,hi);assert len(ff)==1;f=ff[0][0]
  assert f[0]=='I'and f[2][0]=='I';target=e.I(f[2][1],e.I(f[1],f[2][2]))
  tokens=e.postfix(target);start=time.monotonic();first=tokens[0]
  tokens=('Z','L'+first)+tokens[1:]if first in('a','b','c')else tokens
  t=optimize(original,lo,hi,tokens,width=1,zero_bound=6)
  actual,_=e.parse(t,lo,hi);assert len(actual)==1 and actual[0][0]==target
  rows=e.s.sites(t);cfg=e.s.graph_intervals(rows);assert len(rows)==len(oldrows)
  for i in range(len(rows)):
   if i<lo or i>=hi:assert rows[i][1:]==oldrows[i][1:]and cfg[i]==oldcfg[i]
  raw=e.s.compact(rows);name=f'cadj-{variant}-exchange-h{head}.sites.json';(H/name).write_bytes(raw)
  r={'name':name,'source_sha256':hashlib.sha256(raw).hexdigest(),'parent_sha256':hashlib.sha256(src.read_bytes()).hexdigest(),'metrics':e.s.metrics(t),'seconds':time.monotonic()-start,'old_head':f,'new_head':target,'outside_CFG_checked':len(rows)-(hi-lo),'scope':'Full-Q CADJ retained. Fixed propositional antecedent exchange only, not PA196 reduction. Source checks only.'}
  results.append(r);print(json.dumps({k:r[k]for k in ['name','source_sha256','metrics','seconds']}),flush=True)
(H/'cadj-head-exchange-price.json').write_text(json.dumps(results,indent=2)+'\n')
