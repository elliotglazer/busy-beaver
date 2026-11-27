import sys,json
from pathlib import Path
from collections import defaultdict
HERE=Path(__file__).resolve().parent;sys.path.insert(0,str(HERE.parent/'formula-encoding'))
import encoding_experiment as e
s,b=e.s,e.b
new=s.tree(json.loads((HERE.parent/'emitter-sharing/old-nks-control-0.json').read_text()))
def collect(n,p='',out=None):
 if out is None:out=defaultdict(list)
 if s.leaf(n):return out
 out[n].append(p);collect(n[0],p+'0',out);collect(n[1],p+'1',out);return out
op,np=collect(e.tree),collect(new)
for n in e.groups[189]:
 print('old189',s.metrics(n),'retained',n in np,'paths',op[n][:8]);print('children',[(s.metrics(c),[q for q,ns in e.groups.items()if c in ns]) for c in n]);print('row189',e.T[189,0],e.T[189,1])
 if n not in np:
  for m in np:
   if m not in op and any(m[z]==n[z]for z in (0,1)):
    print('newnear',s.metrics(m),'path',np[m][0],'samebranches',[z for z in (0,1)if m[z]==n[z]])
