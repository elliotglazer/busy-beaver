from pathlib import Path
import sys,json
d=Path(__file__).resolve().parent
exec((d/'window.py').read_text().split('def valid(')[0])
ws=defaultdict(list)
for q,v in seen:ws[q,(v>>r)&1].append(v)
choices={}
for e,vs in ws.items():
 pool=None
 for v in vs:
  q=e[0];x=v;h=r;opts=set()
  for tick in range(1,80):
   w,o,q=table[q,(x>>h)&1];x=(x | (1<<h)) if w else (x&~(1<<h));h+=1 if o=='R' else -1
   if abs(h-r)==1 and ((x^v)&~mid)==0:opts.add(((x>>r)&1,'R' if h>r else 'L',q))
   if h<0 or h>2*r or q in ('d:0','halt'):break
  pool=opts if pool is None else pool&opts
  if len(pool)==1:break
 choices[e]=sorted(pool-{table[e]})
report={str(k):v for k,v in choices.items() if v}
(d/'macro-options.json').write_text(json.dumps(report,indent=2))
print(len(report),sum(map(len,report.values())))
