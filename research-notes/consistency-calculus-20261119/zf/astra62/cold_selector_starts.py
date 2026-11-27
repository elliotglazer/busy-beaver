"""Check every possible initial working state on a blank tape for a clean scheduler frame."""
from pathlib import Path
from collections import Counter
import json
root=Path(__file__).resolve().parent
table={}
for line in (root/'cold-selector206.tm').read_text().splitlines():
    q,b,w,d,t=line.split();table[int(q),int(b)]=(int(w),1 if d=='R' else -1,int(t))
meta=json.loads((root/'cold-selector206-receipt.json').read_text())
entry=meta['decoder_entry']; n=meta['states']
rows=json.loads((root/'cold-selector206.sites.json').read_text())
word=rows[25][0]
def frame(h,tape):
    if h-1 not in tape or any((h+i in tape)!=(b=='1') for i,b in enumerate(word)):return None
    if min(tape)!=h-1:return None
    tail=sorted(k for k in tape if k>=h+len(word))
    if not tail or tail[0]-h<48:return None
    cur=tail[0]+1;end=tail[-1];values=[]
    while cur<end:
        if cur in tape:return None
        cur+=1;lo=cur
        while cur in tape:cur+=1
        if cur==lo:return None
        values.append(cur-lo-1)
    if len(values)<10:return None
    regs=[values[j] for j in [6,2,0,4,3,7,8,5,1]]
    if regs[1:]!=[0]*8:return None
    return dict(counter=regs[0],gap=tail[0]-h,head=h,ones=sorted(tape),physical=values)
def run(q,limit):
    h=0;tape=set();blank_seen=set()
    for tick in range(limit+1):
        if q==n:return {'status':'halt','steps':tick}
        if not tape:
            if q in blank_seen:return {'status':'translated_blank_cycle','steps':tick}
            blank_seen.add(q)
        if q==entry:
            f=frame(h,tape)
            if f:return {'status':'scheduler','steps':tick,**f}
        w,d,q=table[q,int(h in tape)]
        if w:tape.add(h)
        else:tape.discard(h)
        h+=d
    return {'status':'bounded','steps':limit}
limit=150000
results=[dict(start=q,**run(q,limit)) for q in range(n)]
out={'step_limit_per_start':limit,'counts':dict(Counter(r['status'] for r in results)),'results':results}
(root/'cold-selector206-alt-start.json').write_text(json.dumps(out,indent=2))
print(out['counts']);print([(r['start'],r['steps'],r.get('counter')) for r in results if r['status']=='scheduler'])

