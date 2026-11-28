import json,itertools,sys,hashlib
from pathlib import Path
D=Path(__file__).resolve().parent
from pysat.solvers import Cadical195
from pysat.formula import IDPool
from pysat.card import CardEnc,EncType
def pair(a,b):return tuple(sorted((a,b)))
def run(path):
 data=json.loads(path.read_bytes())
 raw={(q,b):(w,d,t) for q,b,w,d,t in data['rows']}
 qs=sorted(set(q for q,b in raw));cand=set(itertools.combinations(qs,2))
 def feasible(a,b):
  for s in [0,1]:
   x=raw.get((a,s));y=raw.get((b,s))
   if x and y and (x[:2]!=y[:2] or (x[2]!=y[2] and pair(x[2],y[2]) not in cand)):return False
  return True
 while True:
  good={p for p in cand if feasible(*p)}
  if good==cand:break
  cand=good
 pool=IDPool();edge={p:pool.id(p) for p in sorted(cand)};cls=[]
 for (a,b),v in edge.items():
  for s in [0,1]:
   x=raw.get((a,s));y=raw.get((b,s))
   if x and y and x[2]!=y[2]:cls.append([-v,edge[pair(x[2],y[2])]])
 for q in qs:
  nbr=[n for n in qs if pair(q,n) in edge]
  for a,b in itertools.combinations(nbr,2):
   v=edge.get(pair(a,b));cls.append([-edge[pair(a,q)],-edge[pair(b,q)]]+([v] if v else []))
 saved=[]
 for b in qs:
  prev=[v for (a,t),v in edge.items() if t==b]
  if prev:
   s=pool.id(('save',b));saved.append(s);cls.append([-s]+prev);cls.extend([[-v,s] for v in prev])
 results=[]
 for target in range(len(qs)-len(saved)-1,len(qs)+1):
  need=len(qs)-target
  more=CardEnc.atleast(saved,bound=need,vpool=pool,encoding=EncType.totalizer).clauses if need<=len(saved) else [[]]
  with Cadical195(bootstrap_with=cls+more) as solver:
   sat=solver.solve();results.append([target,sat,solver.accum_stats()])
   if not sat:continue
   yes=set(solver.get_model());reps={q:min([q]+[a for (a,b),v in edge.items() if b==q and v in yes]) for q in qs}
   labels=sorted(set(reps.values()));n=len(labels);m={q:labels.index(r) for q,r in reps.items()};m[192]=n
   assert m[0]==0 and n==target
   tab={}
   for (q,b),(w,d,t) in raw.items():
    key=(m[q],b);value=(w,d,m[t]);assert tab.get(key,value)==value;tab[key]=value
   out=''
   for q,b in itertools.product(range(n),range(2)):
    w,d,t=tab.get((q,b),(b,1,q));out+=f"{q} {b} {w} {'L' if d<0 else 'R'} {t}\n"
   (D/(path.stem+'.tm')).write_bytes(out.encode())
   (D/(path.stem+'.map')).write_text(json.dumps(m))
   break
 return dict(layout=path.stem,roles=len(qs),pairs=len(cand),lower=len(qs)-len(saved),attempts=results,best=n,sha256=hashlib.sha256(out.encode()).hexdigest())

if __name__ == '__main__':
    import re
    family = sys.argv[1] if len(sys.argv) > 1 else 'variant'
    paths = sorted((p for p in D.glob(family+'-*.json') if re.fullmatch(re.escape(family)+r'-\d+',p.stem)),key=lambda p:int(p.stem.rsplit('-',1)[1]))
    if not paths:
        raise SystemExit('No generated candidates in family '+family)
    result = [run(p) for p in paths]
    (D/(family+'-sat.json')).write_text(json.dumps(result,indent=2))
    print([(r['layout'],r['best']) for r in result])
