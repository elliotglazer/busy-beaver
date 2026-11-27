import sys,json,hashlib
from pathlib import Path
HERE=Path(__file__).resolve().parent;sys.path.insert(0,str(HERE.parent/'formula-encoding'))
import encoding_experiment as e
s,b=e.s,e.b
for q,ns in sorted(e.groups.items()):
 if len(ns)>1 or q in (108,157,172,189):
  print('STATE',q,'rows',e.T[q,0],e.T[q,1])
  for n in sorted(ns,key=lambda n:(s.metrics(n)['leaf_occurrences'],repr(n))):
   ps=[p for p in e.paths[q]if s.subtree(e.tree,p)==n]
   print('ROLE',hashlib.sha256(s.compact(s.sites(n))).hexdigest()[:16],s.metrics(n),'suffixes',sorted(set(('1'+p)[-6:]for p in ps)),'first',ps[0])
   print('children',[(c if s.leaf(c) else {'leaves':s.metrics(c)['leaf_occurrences'],'states':[r for r,cs in e.groups.items()if c in cs]})for c in n])
