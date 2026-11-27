import json,itertools,random,time,hashlib
from functools import cache
import encoding_experiment as e
s=e.s
RANGES=[('G',479,888),('seriality',888,1171),('member_subst',1171,1467),('commute',1467,1766),('member_subst2',1766,2062),('distribution',2062,2412),('existential_eq',2412,2643),('bundle',2643,4556)]
PERMS=list(itertools.permutations((3,4,5)))
@cache
def renamed(n,p):
 if s.leaf(n):return (n[0],p[n[1]-3] if n[0] in ('CI','CD') and n[1] in (3,4,5) else n[1])
 return renamed(n[0],p),renamed(n[1],p)
@cache
def size(n):return 1 if s.leaf(n) else size(n[0])+size(n[1])
def change(t,lo,hi,p):
 def go(n,i=0):
  j=i+size(n)
  if j<=lo or hi<=i:return n
  if lo<=i and j<=hi:return renamed(n,p)
  assert not s.leaf(n)
  return go(n[0],i),go(n[1],i+size(n[0]))
 return go(t)
@cache
def build(config):
 t=e.tree
 for (_,lo,hi),pi in zip(RANGES,config):
  if pi:t=change(t,lo,hi,PERMS[pi])
 return t
@cache
def score(config):
 seen=set()
 def go(n):
  if n in seen:return
  seen.add(n)
  if not s.leaf(n):go(n[0]);go(n[1])
 go(build(config));return len(seen)
def main():
 start=time.monotonic();random.seed(215);base=(0,)*len(RANGES);best=(score(base),base);trace=[]
 # Bundle permits only swapping a/b (registers4,5), while c3 remains its matrix/private variable.
 allowed=[range(6)]*7+[[0,1]]
 for restart in range(12):
  c=base if restart==0 else tuple(random.choice(list(x)) for x in allowed)
  for rnd in range(8):
   improved=False
   order=list(range(len(RANGES)));random.shuffle(order)
   for i in order:
    choices=[]
    for pi in allowed[i]:
     cc=c[:i]+(pi,)+c[i+1:];choices.append((score(cc),cc))
    pick=min(choices)
    if pick[0]<score(c):c=pick[1];improved=True
    if (score(c),c)<best:best=(score(c),c);trace.append({'elapsed':time.monotonic()-start,'dag':best[0],'config':best[1]})
   if not improved:break
 t=build(best[1]);rows=s.sites(t);assert s.graph_arithmetic(rows)[0]==s.graph_intervals(rows)
 # Every path and control-depth instruction remains byte-for-byte; only copied parameter registers differ.
 assert [r[0] for r in rows]==[r[0] for r in e.rows]
 assert all(a[1:]==b[1:] for a,b in zip(rows,e.rows) if b[1] not in ['CI','CD'] or b[2] not in [3,4,5])
 output={'scope':'Per-head parameter renaming, logical family unchanged; no physical runtime claim','baseline':s.metrics(e.tree),'best':s.metrics(t),'config':{n:PERMS[pi] for (n,_,_),pi in zip(RANGES,best[1])},'evaluations':score.cache_info().misses,'seconds':time.monotonic()-start,'trace':trace,'sha256':hashlib.sha256(s.compact(rows)).hexdigest()}
 (e.ROOT/'head-permutation-result.json').write_text(json.dumps(output,indent=2)+'\n')
 if best[0]<202:(e.ROOT/'head-permutation-best.json').write_bytes(s.compact(rows))
 print(json.dumps(output,indent=2))
if __name__=='__main__':main()
