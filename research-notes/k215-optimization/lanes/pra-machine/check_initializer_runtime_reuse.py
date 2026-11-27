from pathlib import Path
import json,time
from blank_initializer import read_table
P=Path(__file__).parent
T=read_table(P/'pra328-counter-start/machine.native.tm')
K=read_table(P/'pa-cd2safe-allocated100/repaired.native.tm')
I=json.loads((P/'pra328-counter-start/initializer.json').read_text())
root=84;target=set(I['one_cells']);snap={};q=I['native_start'];h=0;t=set()
for tick in range(10000):
    if q==root:break
    if q not in snap:snap[q]=(h,t.copy(),tick)
    w,d,q=T[q,int(h in t)]
    if w:t.add(h)
    else:t.discard(h)
    h+=d
hits=[];started=time.monotonic();tested=0
for entry,(head,tape,prev)in snap.items():
    if entry in {q for q,b in K}:continue
    for p in sorted({q for q,b in K}):
        q=p;h=head;t=tape.copy();tested+=1
        for n in range(1500):
            if q==root:
                if h==0 and t==target:hits.append({'entry':entry,'runtime':p,'prefix':prev,'suffix':n})
                break
            if q==254 or h < -40 or h>120:break
            w,d,q=K[q,int(h in t)]
            if w:t.add(h)
            else:t.discard(h)
            h+=d
print(json.dumps({'tested':tested,'seconds':time.monotonic()-started,'hits':hits},indent=2))
(P/'initializer-runtime-reuse.json').write_text(json.dumps({'tested':tested,'seconds':time.monotonic()-started,'hits':hits},indent=2)+'\n')
