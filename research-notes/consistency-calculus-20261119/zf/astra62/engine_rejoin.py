"""Allow a changed decoder step to rejoin the original trace inside the register engine."""
from pathlib import Path
import json,time
from functools import lru_cache
root=Path(__file__).resolve().parent
ns={'__file__':str(root/'warm_repair.py')};exec((root/'warm_repair.py').read_text(encoding='utf-8-sig').split('work=0;passed=0')[0],ns)
globals().update({k:ns[k] for k in ['base','warm','cold','check_boot','ENTRY']})
N=18
@lru_cache(None)
def tails(k,h,bs,n):
    q,b=k;seen=set()
    for _ in range(N):
        if not 0<=h<n or q==206:break
        b=(bs>>h)&1;w,d,q=base[q,b]
        if w!=b:bs^=1<<h
        h+=d
        seen.add((q,h,bs))
        if q==ENTRY:break
    return seen
def one(k,ac,ctx):
    h,bs,n,*_=ctx
    targets=tails(k,h,bs,n)
    b=k[1];w,d,q=ac
    if w!=b:bs^=1<<h
    h+=d
    for _ in range(N+2):
        if (q,h,bs) in targets:return True
        if not 0<=h<n or q==206:return False
        bb=(bs>>h)&1;w,dd,t=ac if (q,bb)==k else base[q,bb]
        if w!=bb:bs^=1<<h
        h+=dd;q=t
    return False
# Direction and destination variants include all working states plus halt.
passed=0;trials=0;changed=[];start=time.monotonic()
for k,ww in warm.items():
    if k not in cold:continue
    warmset=sorted(ww,key=lambda v:(v[2],v[0]))
    for w in (0,1):
        for d in (-1,1):
            for q in range(207):
                ac=w,d,q
                if ac==base[k]:continue
                trials+=1
                if not all(one(k,ac,ctx) for ctx in warmset):continue
                passed+=1
                if all(one(k,ac,ctx) for ctx in cold[k]):continue
                result=check_boot(k,ac)
                changed.append(dict(row=k,action=ac,old=base[k],boot=result))
out={'old_rejoin_steps':N,'new_rejoin_steps':N+2,'trials':trials,'warm_rejoins':passed,'unmatched_cold':changed,'seconds':time.monotonic()-start}
(root/'engine-rejoin.json').write_text(json.dumps(out,indent=2))
print(trials,passed,len(changed),[(v['row'],v['action'],v['boot'][:2]) for v in changed if v['boot'][0]!='halt'][:12])

