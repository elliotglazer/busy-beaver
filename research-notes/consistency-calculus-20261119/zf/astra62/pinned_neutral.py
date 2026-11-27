from pathlib import Path
import json,time
from collections import defaultdict,Counter
from functools import lru_cache
root=Path(__file__).resolve().parent
def read(p):
    return {(int(q),int(b)):(int(w),1 if d=='R' else -1,int(t)) for q,b,w,d,t in (x.split() for x in p.read_text().splitlines())}
stem='pinned207';base=read(root/(stem+'.tm'));meta=json.loads((root/(stem+'-receipt.json')).read_text());num=meta['states']
deck=json.loads((root/(stem+'-engine-windows.json')).read_text());cap=deck['cap'];W={(q,b):set(map(tuple,ws)) for q,b,ws in deck['windows']};cold=defaultdict(set)
q=h=0;tape=set()
for tick in range(58616):
    b=int(h in tape);k=q,b
    if k in W:
        xs=sum(int(h+j-cap in tape)<<j for j in range(2*cap));cold[k].add((cap,xs,cap*2))
    w,d,q=base[k]
    if w:tape.add(h)
    else:tape.discard(h)
    h+=d
assert q==meta['decoder_entry']
for k,cc in cold.items():W[k].update(cc)
W={k:sorted(v,key=lambda f:f[2]) for k,v in W.items()}
N=14
@lru_cache(maxsize=160000)
def targets(k,h,bs,n):
    q=k[0];out=set()
    for j in range(N):
        if q==num or not 0<=h<n:break
        b=(bs>>h)&1;w,d,q=base[q,b]
        if w!=b:bs^=1<<h
        h+=d;out.add((q,h,bs))
    return out
def one(k,ctx,edit):
    h,bs,n=ctx;ts=targets(k,h,bs,n);q=k[0]
    for j in range(N+6):
        if q==num or not 0<=h<n:return False
        b=(bs>>h)&1;w,d,q=edit.get((q,b),base[q,b])
        if w!=b:bs^=1<<h
        h+=d
        if (q,h,bs) in ts:return True
    return False
def check(edit):
    return all(all(one(k,ctx,edit) for ctx in W[k]) for k in edit)
def active(edit):
    seen=set();todo=[0]
    while todo:
        q=todo.pop()
        if q==num or q in seen:continue
        seen.add(q);todo.extend(edit.get((q,b),base[q,b])[2] for b in (0,1))
    return seen
if __name__=='__main__':
    start=time.monotonic();opts=defaultdict(list);isolated=[]
    for k,contexts in W.items():
        for q in range(num+1):
            for w in (0,1):
                for d in (-1,1):
                    ac=(w,d,q); edit={k:ac}
                    if ac==base[k] or not check(edit):continue
                    opts[k].append(ac)
                    if len(active(edit))<num:isolated.append([k,ac])
    incoming=defaultdict(list)
    for k,(w,d,t) in base.items():incoming[t].append(k)
    options={z:[(k,[v for v in opts[k] if v[2]!=z]) for k in vv] for z,vv in incoming.items() if z not in (0,num)}
    uncovered={z:sum(not acts for k,acts in ls) for z,ls in options.items()}
    report={'neutral_actions':[[k,aa] for k,aa in opts.items() if aa],'immediate_reductions':isolated,'missing_incoming_redirects':uncovered,'seconds':time.monotonic()-start}
    (root/'pinned207-neutrals.json').write_text(json.dumps(report,separators=(',',':')))
    print(sum(len(v) for v in opts.values()),isolated,Counter(uncovered.values()),'zero',[z for z,d in uncovered.items() if d==0])

