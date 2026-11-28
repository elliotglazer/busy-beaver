import json, hashlib
from collections import deque
from pathlib import Path
here=Path(__file__).resolve().parent
old=here.parent/'b-bb100000-20261127'
a=json.loads((old/'q_small.actions.json').read_bytes())
n=len(a)//2
def explore(r):
    w=2*r+1; mask=(1<<w)-1
    seen=bytearray((2**w)*n); see=[0]*n; todo=deque([0]); seen[0]=1; total=0
    phase=json.loads((old/'q_small.json').read_bytes())['layout']['phase']
    for patch in range(mask+1):
        k=phase*(mask+1)+patch; seen[k]=1;todo.append(k)
    while todo:
        q,p=divmod(todo.popleft(),mask+1); total+=1; b=p>>r&1; see[q]|=1<<b
        act=a[2*q+b]; j=act>>2
        if j==n:continue
        v=(p&~(1<<r))|((act&1)<<r)
        if act&2: base=v>>1; unknown=1<<(w-1)
        else:base=(v<<1)&mask;unknown=1
        offset=j*(1<<w)+base
        for k in (offset,offset+unknown):
            if not seen[k]: seen[k]=1;todo.append(k)
    return see,total
for r in (4,):
    b,t=explore(r); print(r,t,b.count(0),b.count(1)+b.count(2),flush=True)
live=[i for i,x in enumerate(b) if x]; ren={i:k for k,i in enumerate(live)};ren[n]=len(live)
out=[]
for i in live:
    for bit in range(2):
        src=bit if b[i]&(1<<bit) else 1-bit
        act=a[2*i+src]; out.append(4*ren[act>>2]+(act&3))
(here/'reached.json').write_text(json.dumps(b,separators=(',',':')))
(here/'pruned.json').write_text(json.dumps(out,separators=(',',':')))

def merge(rows, masks):
    size=len(masks)
    pairkeys={}
    both=[]; half={1:[],2:[]}
    for q,m in enumerate(masks):
        if m==3:
            key=tuple(rows[2*q:2*q+2]); pairkeys.setdefault(key,len(pairkeys))
        else: half[m].append(q)
    bank=list(pairkeys); parent=[None]*size
    for q in range(size):
        if masks[q]==3:parent[q]=pairkeys[tuple(rows[2*q:2*q+2])]
    ix=[{},{}]
    for k,(x,y) in enumerate(bank):
        ix[0].setdefault(x,k);ix[1].setdefault(y,k)
    extra=[{},{}]
    for bit in range(2):
        for q in half[1<<bit]:
            act=rows[2*q+bit]
            if act in ix[bit]:parent[q]=ix[bit][act]
            else:extra[bit].setdefault(act,[]).append(q)
    L,R=[list(x.items()) for x in extra]
    for i in range(max(len(L),len(R))):
        x,lc=L[i] if i<len(L) else (None,[])
        y,rc=R[i] if i<len(R) else (None,[])
        idx=len(bank)
        bank.append((y if x is None else x,x if y is None else y))
        for q in lc+rc:parent[q]=idx
    perm=list(range(len(bank)));perm[0],perm[parent[0]]=parent[0],0
    mapping=[perm[j] for j in parent]+[len(bank)]
    new=[0]*(2*len(bank));newm=[0]*len(bank)
    for q,m in enumerate(masks):newm[mapping[q]]|=m
    for j,two in enumerate(bank):
        for bit,act in enumerate(two):new[2*perm[j]+bit]=4*mapping[act>>2]+(act&3)
    for q,m in enumerate(masks):
        for bit in range(2):
            if m&(1<<bit):
                aa=rows[2*q+bit]
                assert new[2*mapping[q]+bit]==4*mapping[aa>>2]+(aa&3)
    return new,newm,mapping
rows=out; masks=[b[q] for q in live]; mp=[ren.get(q,-1) for q in range(n+1)]
sizes=[len(rows)//2]
while True:
    nxt,nmask,m=merge(rows,masks)
    if len(nxt)>=len(rows):break
    sizes.append(len(nxt)//2);rows,masks=nxt,nmask;mp=[m[q] if q>=0 else -1 for q in mp]
for q,mask in enumerate(b):
    for bit in (0,1):
        if mask&(1<<bit):
            aa=a[2*q+bit];assert rows[2*mp[q]+bit]==4*mp[aa>>2]+(aa&3)
count=len(rows)//2; name='q'+str(count)
buf=''.join(f'{i//2} {i%2} {ac&1} {"R" if ac&2 else "L"} {ac>>2}\n' for i,ac in enumerate(rows)).encode()
(here/(name+'.tm')).write_bytes(buf)
(here/'map.json').write_text(json.dumps(mp,separators=(',',':')))
print(json.dumps({'sizes':sizes,'states':count,'sha256':hashlib.sha256(buf).hexdigest(),'phase':mp[json.loads((old/'q_small.json').read_bytes())['layout']['phase']]}))


