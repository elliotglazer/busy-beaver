from pathlib import Path
exec((Path(__file__).parent/'rotation_search.py').read_text(encoding='utf-8-sig').split('start=time.monotonic();new,hist=')[0])
BASE=HERE.parent/'formula-encoding'/'ks-qi-no-readA-oldK.json';raw=BASE.read_bytes();rows=json.loads(raw);t=s.tree(rows);N=[];intern={};boundary.cache_clear();bounds.cache_clear();root=convert(t)
from functools import lru_cache
@lru_cache(None)
def badcount(q,run=0,bad=False):
 if leaf(q):return int(bad)
 a,b=N[q];return badcount(a,run+1,bad or run+1>6)+badcount(b,0,bad)
def score(q):
 m=stats(q);return m['maximum_zero_run'],badcount(q),m['dag_nodes'],m['maximum_depth']
base=root;history=[];start=time.monotonic()
for rnd in range(40):
 cur=score(root);opts=[]
 for q in sorted(reachable(root)):
  for dr,n in rotations(q):
   r=replace(root,q,n);sc=score(r)
   if sc<cur:opts.append((sc,q,dr,r))
 if not opts:break
 opts.sort(key=lambda x:x[:3]);best=opts[0];history.append({'round':rnd,'before':cur,'after':best[0],'node':best[1],'direction':best[2]});root=best[3]
 if score(root)[0]<=6:break
rr=expand(root)
assert [r[1:]for r in rr]==[r[1:]for r in rows]
assert s.graph_arithmetic(rr)[0]==s.graph_intervals(rr)==s.graph_intervals(rows)
report={'baseline':stats(base),'final':stats(root),'seconds':time.monotonic()-start,'history':history,'same_word_and_full_cfg':True,'source_semantics':'K/S+bundledQI, A=U numeric input, original K; calibration and runtime still required.'}
(HERE/'ks-qi-zero-repaired.json').write_bytes(s.compact(rr));(HERE/'ks-qi-zero-repaired-result.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report,indent=2))
