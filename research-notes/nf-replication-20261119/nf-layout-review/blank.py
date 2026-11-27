import sys,json
from pathlib import Path
out=Path(__file__).resolve().parent
sys.path.insert(0,str(out.parent))
import independent_replay194 as r
r.SITES=json.loads((out/"../nf187-source/nf-surgical.sites.json").read_bytes());r.PC={p:i for i,(p,k,x) in enumerate(r.SITES)};r.DEPTH=max(map(len,r.PC))
r.TABLE,r.INDEX,r.START=r.read_table(out/"joint.tm");r.HALT=r.INDEX["halt"];r.ENTRY=r.INDEX["d:0"]
q,h,t=r.START,r.CENTER,0
first=(40,r.CENTER-1,r.CENTER-1+32,[-1,0,0,2,0,0,0,0,0],[0]*12)
want=(r.ENTRY,first[1],r.encode(first))
for tick in range(100000):
    if (q,h,t)==want:break
    mask=1<<h;w,d,q=r.TABLE[2*q+bool(t&mask)];h+=d
    t=t|mask if w else t&~mask
else:raise Exception("first AX not reached")
print("first frame",tick)
f=first
for i in range(500):
    try:n,f,(q,h,t)=r.complete(f,(q,h,t))
    except Exception as err:
        print(i,f[:3],err);raise
    tick+=n
    if f[2]-f[1]>=r.DEPTH+11:
        print("margin attained",tick,i+1,f[:4]);break
else:raise Exception("margin not attained")

