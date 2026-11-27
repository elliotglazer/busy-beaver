"""One-row warm-equivalent decoder redirections, explicitly allowing a changed cold boot."""
from pathlib import Path
from collections import defaultdict
import hashlib,json,time
root=Path(__file__).resolve().parent
old=root.parent
meta=json.loads((root/'ax-implicit-mp-receipt.json').read_text())
rows=json.loads((root/'ax-implicit-mp.sites.json').read_text())
def read(file):
    return {(int(q),int(b)):(int(w),1 if d=='R' else -1,int(t)) for q,b,w,d,t in (line.split() for line in file.read_text().splitlines())}
native_names=json.loads((old/'mp-fallthrough206-receipt.json').read_text())['native_to_dense']
names={int(k):v for k,v in meta['base_names'].items()}
original=read(old/'baseline/data/zf209.tm')
visited=set();todo=[0]
while todo:
    q=todo.pop()
    if q in (74,209) or q in visited:continue
    visited.add(q);todo.extend(original[q,b][2] for b in (0,1))
region={names[native_names[str(q)]] for q in range(209) if q not in visited and all(original[q,b][2]!=q for b in (0,1)) and str(q) in native_names and native_names[str(q)] in names}
base=read(root/'ax-implicit-mp.tm');ENTRY=meta['decoder_entry']
def symbol_bits(xs):return 1+sum(b<<(j+1) for j,b in enumerate(xs))
warm=defaultdict(set);cold=defaultdict(set)
def collect(bits,length,dest):
    q=ENTRY; h=1; original_bits=bits;states=[]
    for _ in range(100):
        if not 0<=h<length:raise ValueError(('unknown',length,h))
        b=(bits>>h)&1; states.append((q,b,h,bits))
        w,d,q=base[q,b]
        if w!=b:bits^=1<<h
        h+=d
        if q not in region:break
    else:raise ValueError('fuel')
    for z,b,y,bs in states:dest[z,b].add((y,bs,length,q,h,bits))
inputs=set()
for p,_,_ in rows:
    inputs.add((symbol_bits(list(map(int,p)))+(1<<49),50))
def prefix(segs,n):
    out=[]
    for x in segs:
        if x[0]=='b':out.append(x[1])
        elif x[0]=='r':
            out.extend([x[1]]*min(x[3],n-len(out)))
            if x[2] and len(out)<n:break
        else:break
        if len(out)>=n:return out[:n]
    return out
for v in json.loads((root/'ax-implicit-mp-interior.json').read_text()):
    _,onl,L,R=v['state'];assert not onl and prefix(L,1)==[1]
    xs=prefix(R,40);inputs.add((symbol_bits(xs),1+len(xs)))
for bs,k in inputs:collect(bs,k,warm)
q=h=0;tape=set()
for tick in range(44442):
    if q==206:break
    if q==ENTRY:
        assert h-1 in tape
        bs=symbol_bits([int(h+i in tape) for i in range(49)])
        collect(bs,50,cold)
    b=int(h in tape);w,d,q=base[q,b]
    if w:tape.add(h)
    else:tape.discard(h)
    h+=d
assert tick==44441
def fits(k,action,ctx):
    b=k[1];w,d,q=action
    for h,bits,limit,end,eh,eb in ctx:
        if b!=w:bits^=1<<h
        h+=d
        for _ in range(80):
            if (q,h,bits)==(end,eh,eb):break
            if q not in region or not 0<=h<limit:return False
            bit=(bits>>h)&1; w2,d2,t=action if (q,bit)==k else base[q,bit]
            if w2!=bit:bits^=1<<h
            h+=d2;q=t
        else:return False
        # restore the next context's initial action state
        w,d,q=action
    return True
def check_boot(k,action):
    q=h=0;ones=set()
    for tick in range(150001):
        if q==206:return 'halt',tick,None
        if q==ENTRY:
            p=rows[25][0]
            if h-1 in ones and all((h+j in ones)==(v=='1') for j,v in enumerate(p)) and min(ones)==h-1:
                positions=sorted(j for j in ones if j>=h+len(p))
                if positions and positions[0]-h>=48:
                    cur=positions[0]+1;su=positions[-1];values=[]
                    while cur<su and cur not in ones:
                        cur+=1;a=cur
                        while cur in ones:cur+=1
                        if cur==a:break
                        values.append(cur-a-1)
                    if cur>su and len(values)>=10 and all(values[j]==0 for j in [2,0,4,3,7,8,5,1]):
                        return 'scheduler',tick,dict(counter=values[6],head=h,ones=sorted(ones))
        b=int(h in ones);w,d,q=action if (q,b)==k else base[q,b]
        if w:ones.add(h)
        else:ones.discard(h)
        h+=d
    return 'bounded',150000,None
work=0;passed=0;altered=[];start=time.monotonic()
for k,cs in warm.items():
    if k not in cold:continue
    cc=list(cs);cc.sort(key=lambda v:(v[2],v[0]))
    for tq in range(207):
        for w in (0,1):
            for d in (-1,1):
                ac=(w,d,tq)
                if ac==base[k]:continue
                work+=1
                if not fits(k,ac,cc):continue
                passed+=1
                if fits(k,ac,cold[k]):continue
                boot=check_boot(k,ac)
                altered.append(dict(row=k,old=base[k],action=ac,boot=boot))
result={'scope':'single decoder row; exact old warm exit required before leaving decoder region; all 206 targets + halt, both writes and directions for cold-reached rows','warm_inputs':len(inputs),'warm_rows':len(warm),'cold_rows':len(cold),'trials':work,'warm_equivalent':passed,'changed_cold_exits':altered,'seconds':time.monotonic()-start,'table_sha256':meta['sha256']}
(root/'warm-repair.json').write_text(json.dumps(result,indent=2))
print({k:v if k!='changed_cold_exits' else len(v) for k,v in result.items()})

