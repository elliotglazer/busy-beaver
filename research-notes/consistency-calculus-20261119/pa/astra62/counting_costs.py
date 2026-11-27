from pathlib import Path
import json,hashlib
from collections import Counter
here=Path(__file__).resolve().parent
def tree_sizes(rows):
 tr={}
 for p,k,x in rows:
  g=tr
  for u in p[:-1]:g=g.setdefault(u,{})
  g[p[-1]]=(k,x)
 pool=set()
 def f(t):
  v=t if isinstance(t,tuple) else (f(t['0']),f(t['1']))
  pool.add(v);return v
 f(tr);return len(pool)
res={}
for stem in ["pa-counting-6469","pa-counting-joint","pa-counting-joint-shared"]:
 rows=json.loads((here/(stem+".sites.json")).read_bytes())
 s={}
 for suf in ["","-reuse","-reuse-trimmed"]:
  p=here/(stem+suf+".tm");qs={ln.split()[0] for ln in p.read_text().splitlines()[1:]}
  s[suf or "aligned"]={"count":len(qs),"state_groups":dict(Counter(q.split(':')[0] for q in qs))}
 res[stem]={"source_length":len(rows),"source_dag":tree_sizes(rows),"tables":s}
(here/"counting-costs.json").write_text(json.dumps(res,indent=2)+'\n')
print([(k,v["source_dag"],v["tables"]["-reuse-trimmed"]["count"]) for k,v in res.items()])
