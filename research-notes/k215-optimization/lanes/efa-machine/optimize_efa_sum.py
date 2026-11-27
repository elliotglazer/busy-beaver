"""Bounded per-axiom parenthesization of the complete sum-candidate source."""
from pathlib import Path
import json,time,hashlib
import price_efa_sum as p
import word_dp
m,q,s=p.m,p.q,p.s
word_dp.e.mac=m.mac.copy()
here=Path(__file__).parent
rows=json.loads((here/'efa-sum.sites.json').read_text());tree=s.tree(rows)
start=time.monotonic();baseline=s.metrics(tree);events=[]
lo=41+len(m.d.flat(m.d.mac['readB']))+len(m.d.flat(m.d.mac['readA']))
ranges=[]
for i,formula in enumerate(p.axes):
    tokens=q.tokens(formula);size=sum(len(m.d.flat(m.mac[t])) for t in tokens)
    ranges.append((i,lo,lo+size,tokens));lo+=size
for i,lo,hi,tokens in reversed(ranges):
    if time.monotonic()-start>35:break
    before=s.metrics(tree)
    try:new=word_dp.optimize(tree,lo,hi,tokens,width=1,zero_bound=6)
    except (RuntimeError,ValueError) as err:
        events.append({'axiom':i,'result':'bounded-no-result','reason':str(err)})
        continue
    after=s.metrics(new)
    if after['maximum_zero_run']<=6 and after['dag_nodes']<before['dag_nodes']:
        tree=new;events.append({'axiom':i,'saved':before['dag_nodes']-after['dag_nodes']})
    else:events.append({'axiom':i,'saved':0})
newrows=s.sites(tree);cfg,checks=s.graph_arithmetic(newrows)
assert cfg==s.graph_intervals(newrows)==s.graph_intervals(rows)
assert m.d.flat(tree)==m.d.flat(s.tree(rows))
raw=(json.dumps(newrows,separators=(',',':'))+'\n').encode('ascii')
out={'status':'OPTIMIZED_REGISTER_SOURCE_NOT_BINARY_TM','baseline':baseline,
     'final':s.metrics(tree),'events':events,'seconds':time.monotonic()-start,
     'source_sha256':hashlib.sha256(raw).hexdigest(),'CFG_checks':checks,
     'exact_instruction_word_and_CFG_preserved':True,'reverse_EFA_comparison':'OPEN'}
(here/'efa-sum-optimized.sites.json').write_bytes(raw)
(here/'efa-sum-optimization.json').write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps(out))
