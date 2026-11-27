import sys,json
from pathlib import Path
from collections import defaultdict
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'formula-encoding'))
import encoding_experiment as e
s,b=e.s,e.b
new=s.tree(json.loads((HERE.parent/'emitter-sharing/old-nks-control-0.json').read_text()))
def nodes(n):
 out=set()
 def go(n):
  if n in out:return
  out.add(n)
  if not s.leaf(n):go(n[0]);go(n[1])
 go(n);return out
O=nodes(e.tree);N=nodes(new);oldonly=O-N;newonly=N-O
frozen={tuple(x) for x in json.loads((HERE/'frozen_engine_rows219.json').read_text())['rows']}
frozen.discard((92,1));frozen|={(81,0),(111,0),(111,1),(104,0),(128,0)}
oldstates={n:{q for q,ns in e.groups.items() if n in ns} for n in O if not s.leaf(n)}
freed={q for q,ns in e.groups.items() if ns<=oldonly}
print('delta',len(oldonly),len(newonly),'freed',sorted(freed))
print('protection',[(q,[bit for bit in (0,1) if (q,bit) in frozen],e.T[q,0],e.T[q,1]) for q in sorted(freed)])
print('new shapes',[(s.metrics(n), n[0] in N-O, n[1] in N-O) for n in newonly if not s.leaf(n)])
r={'old_only_nodes':len(oldonly),'new_only_nodes':len(newonly),'freed_states':sorted(freed),'freed_protected_rows':[[q,bit] for q in sorted(freed) for bit in (0,1) if(q,bit)in frozen]}
(HERE/'same-word-allocation-census.json').write_text(json.dumps(r,indent=2)+'\n')
