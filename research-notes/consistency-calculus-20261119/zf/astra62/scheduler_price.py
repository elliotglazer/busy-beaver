"""Price fair scheduler initializers using native source donors and full table pruning."""
from pathlib import Path
from collections import Counter,defaultdict
from itertools import product
import hashlib,json,time
root=Path(__file__).resolve().parent
ns={'__file__':str(root/'neutral_rotate.py')}
exec((root/'neutral_rotate.py').read_text(encoding='utf-8-sig').split('orig=boot(base,50000)')[0],ns)
for k in ['base','entry','tree','rows','s','groups','prefixes','boot','bootns']:globals()[k]=ns[k]
old=root.parent
donors=defaultdict(list)
for q,gs in groups.items():
    if len(gs)==1:donors[next(iter(gs))].append(q)
at={p:q for q,ps in prefixes.items() for p in ps}
native={int(k):v for k,v in json.loads((old/'mp-fallthrough206-receipt.json').read_text())['native_to_dense'].items()}
D=lambda x:('CD',x)
I=lambda x:('CI',x)
C=lambda x:('CC',x)
def seq(*v):
    t=v[-1]
    for x in reversed(v[:-1]):t=(x,t)
    return t
def shapes(v):
    if len(v)==1:return [v[0]]
    return [(a,b) for k in range(1,len(v)) for a in shapes(v[:k]) for b in shapes(v[k:])]
def word(t):return [list(r[1:]) for r in s.sites(t)]
target='10001';orig=s.subtree(tree,target)
l,r=orig
moves={
    'seed-plus-one-early':([I(8),l,r],1),
    'seed-plus-one-late':([l,r,I(8)],1),
    'seed-plus-one-middle':([l,I(8),r],1),
    'clear-cache-early':([(D(5),C(1)),l,r],0),
    'clear-cache-middle':([l,(D(5),C(1)),r],0),
    'clear-cache-late':([l,r,(D(5),C(1))],0),
}
def calib(t,seedplus,clear):
    rs=s.sites((t,('CH',None))); g=s.graph_intervals(rs)
    assert g==s.graph_arithmetic(rs)[0]
    for n in range(5):
        for h in range(4):
            v=[n,3,4,0,2,h,0,0,0];pc=0
            for tick in range(200):
                p,o,x=rs[pc];ds=g[pc][1]
                if o=='CH':break
                if o=='CI':v[x]+=1
                if o=='CD':
                    iszero=v[x]==0
                    if not iszero:v[x]-=1
                    pc=ds[0 if iszero else 1];continue
                pc=ds[0]
            else:return False
            if v!=[n+1,3,4,0,2,0 if clear else h,0,0,n+seedplus]:return False
    return True
def prep(t):
    T=dict(base)
    def allocate(pair):
        for q,b in T:
            if b==0 and (T[q,0],T[q,1])==pair:return q
        q=max(206,max(a for a,b in T))+1
        T[q,0],T[q,1]=pair
        return q
    selectors=[21,24,48,31,46,51,56,32,35]
    def asnode(t):
        if t in donors:return donors[t][0]
        if s.leaf(t):
            o,x=t
            if o in ('CI','CD'):
                return allocate(((0,1,native[47 if o=='CI' else 23]),(0,1,native[selectors[x]])))
            raise ValueError(('control-left',t))
        return allocate(tuple(branch(t[i],i) for i in (0,1)))
    def branch(t,b):
        if s.leaf(t) and t[0]=='CC':
            if b!=1:raise ValueError(('control-direction',t))
            return (0,-1,native[{1:2,2:15,3:94}[t[1]]])
        return (b,1,asnode(t))
    row=(1,1,asnode(t))
    for j in reversed(range(len(target))):
        q=at[target[:j]];b=int(target[j])
        if sum(z==q for w,d,z in T.values())==1 or j==0:
            T[q,b]=row;break
        pair=[T[q,0],T[q,1]];pair[b]=row;row=int(target[j-1]),1,allocate(tuple(pair))
    active=set();todo=[0]
    while todo:
        z=todo.pop()
        if z in active or z==206:continue
        active.add(z);todo.extend(T[z,b][2] for b in (0,1))
    return T,active
proposals=[]
for name,(ls,k) in moves.items():
    proposals.extend((name,t,k,name.startswith('clear-')) for t in shapes(ls))
# Reorder the two increments in the do-while restore, collecting valid control shapes.
for order in [(0,8),(8,0)]:
    for left in shapes([D(0),I(6),C(2)]):
        for count in range(1,4):
            for right in shapes([I(order[0]),I(order[1]),D(6),C(count)]):
                proposals.append(('moved-cursor-'+str(order), (left,right),1,False))
records=[];tables=set();start=time.monotonic()
for name,t,k,clear in proposals:
    if not calib(t,k,clear):continue
    try:T,active=prep(t)
    except ValueError:continue
    key=tuple((q,b,w,d,z) for (q,b),(w,d,z) in sorted(T.items()) if q in active)
    if key in tables:continue
    tables.add(key)
    r={'name':name,'states':len(active),'scheduler':s.sites(t)};records.append(r)
    if len(active)>207:continue
    nr=s.sites(s.replace(tree,target,t));assert nr[25][0]==rows[25][0]
    # A small table may be physically wrong. Boot first, then full arbitrary-register replay on survivors.
    status,tick,f,reads=boot(T,300000);r.update(boot=status,steps=tick)
    if len(active)<=206 or status=='scheduler':
        tag='sched-'+str(len(records));names={q:i for i,q in enumerate(sorted(active))};names[206]=len(active)
        literal=''.join(f'{names[q]} {b} {w} {"R" if d==1 else "L"} {names[z]}\n' for(q,b),(w,d,z) in sorted(T.items()) if q in active)
        (root/(tag+'.tm')).write_bytes(literal.encode());(root/(tag+'.sites.json')).write_bytes(s.compact(nr))
        r.update(stem=tag,table_sha256=hashlib.sha256(literal.encode()).hexdigest(),frame=f)
        rec=dict(states=len(active),sha256=r['table_sha256'],source_sha256=hashlib.sha256((root/(tag+'.sites.json')).read_bytes()).hexdigest(),base_names=names,decoder_entry=names[entry],source_instructions=len(nr))
        (root/(tag+'-receipt.json')).write_text(json.dumps(rec,indent=2))
out=dict(proposals=len(proposals),calibrated_tables=len(records),minimum=min(r['states'] for r in records),records=records,seconds=time.monotonic()-start)
(root/'scheduler-prices.json').write_text(json.dumps(out,indent=2))
print(len(proposals),len(records),out['minimum'],[(r['name'],r['states'],r.get('boot'),r.get('steps')) for r in records])

