"""Warm-equivalent one-row probes across the decoder and the non-oracle register-engine rows."""
from collections import defaultdict,Counter
from pathlib import Path
from functools import lru_cache
import json,time
root=Path(__file__).resolve().parent
ns={'__file__':str(root/'warm_repair.py')};initial=(root/'warm_repair.py').read_text(encoding='utf-8-sig')
exec(initial.split('def symbol_bits')[0] + '\n' + initial.split('def check_boot')[1].split('work=0;passed=0')[0].join(['def check_boot','']),ns)
base=ns['base'];ENTRY=ns['ENTRY']
wins=json.loads((root/'warm-engine-windows.json').read_text())
warm={(q,b):ww for q,b,ww in wins['windows']};cap=wins['cap']
cold=defaultdict(set)
q=h=0;tape=set()
for tick in range(44442):
    if q==206:break
    b=int(h in tape)
    if (q,b) in warm:
        n=2*cap;bs=sum(int(h+i-cap in tape)<<i for i in range(n))
        cold[q,b].add((cap,bs,n))
    w,d,q=base[q,b]
    if w:tape.add(h)
    else:tape.discard(h)
    h+=d
assert tick==44441
N=12
@lru_cache(maxsize=50000)
def targets(k,h,bs,n):
    q,b=k;out=set()
    for _ in range(N):
        if q==206 or not 0<=h<n:break
        b=(bs>>h)&1;w,d,q=base[q,b]
        if w!=b:bs^=1<<h
        h+=d;out.add((q,h,bs))
    return out
def fits(k,ac,ctx):
    h,bs,n=ctx;ts=targets(k,h,bs,n);q,b=k
    for _ in range(N+3):
        if q==206 or not 0<=h<n:break
        bb=(bs>>h)&1;w,d,q=ac if (q,bb)==k else base[q,bb]
        if bb!=w:bs^=1<<h
        h+=d
        if (q,h,bs) in ts:return True
    return False
trials=0;passed=0;changed=[];neutral=[]; incoming=Counter(t for w,d,t in base.values());start=time.monotonic()
for k,cs in warm.items():
    if k not in cold:continue
    cc=sorted(cs,key=lambda x:x[2])
    for w in [0,1]:
        for d in [-1,1]:
            for q in range(207):
                ac=w,d,q
                if ac==base[k]:continue
                trials+=1
                if not all(fits(k,ac,ctx) for ctx in cc):continue
                passed+=1
                neutral.append([k,ac,incoming[base[k][2]]])
                if all(fits(k,ac,ctx) for ctx in cold[k]):continue
                result=ns['check_boot'](k,ac)
                changed.append(dict(row=k,action=ac,old=base[k],result=result))
(root/'implicit-neutral-actions.json').write_text(json.dumps(neutral))
print('free',[(k,ac) for k,ac,deg in neutral if deg==1 and ac[2]!=base[k][2]])
res=dict(window=cap,old_steps=N,new_steps=N+3,warm_rows=len(warm),cold_rows=len(cold),trials=trials,warm_rejoins=passed,changed=changed,seconds=time.monotonic()-start)
(root/'full-engine-rejoin.json').write_text(json.dumps(res,indent=2))
print(trials,passed,len(changed),Counter(v['result'][0] for v in changed),[(v['row'],v['action']) for v in changed if v['result'][0]=='scheduler'])

