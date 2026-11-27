from pathlib import Path
import sys,json,ctypes as c,random,time
root=Path(__file__).resolve().parent
base=root.parent/'nf187-source'
sys.path.insert(0,str(root.parent))
from phase_search import load_table,make_cases,reachable,Config,Scenario
def raw(p):
    return { (q,int(b)):(int(w),d,z) for line in p.read_text().splitlines() if not line.startswith('#') for q,b,w,d,z in [line.split()] }
start=raw(base/'nf-surgical-trimmed.tm')
old=raw(base/'nf192.rerendered.tm')
# Supply stable, shadow copies of changed original nodes. Preserve physical kernel
# endpoints and recursive decoder entry to use the new dispatch on every return.
shadow={q:(q if q=='d:0' or q.startswith('k:') or q=='halt' else 'donor_'+q) for q in {q for q,b in old}|{'halt'}}
combined=dict(start)
for (q,b),(w,d,z) in old.items():
    if shadow[q]!=q or (q,b) not in start:combined[shadow[q],b]=w,d,shadow[z]
# Coinductive equality over the union merges duplicate reachable and donor
# SCCs before pricing an off-graph transition. Retain actual frame labels.
keys=sorted({q for q,b in combined})
fixed={q for q in keys if q.startswith('k:') or q=='d:0'}
color={q:(i+1 if q in fixed else 0) for i,q in enumerate(keys)}
while True:
    classes={};new={}
    for q in keys:
        rows=tuple((w,d,color.get(z,-1)) for b in (0,1) for w,d,z in [combined[q,b]])
        key=(q if q in fixed else None,rows)
        new[q]=classes.setdefault(key,len(classes))
    if new==color:break
    color=new
represent={}
for q in sorted(keys,key=lambda q:(q.startswith('donor_'),q)):represent.setdefault(color[q],q)
alias={q:represent[color[q]] for q in keys};alias['halt']='halt'
combined={(alias[q],b):(w,d,alias[z]) for (q,b),(w,d,z) in combined.items()}
names=sorted({q for q,b in combined})+['halt'];ids={q:i for i,q in enumerate(names)}
n=len(names)-1
T=(c.c_int*(2*n))(*(4*ids[z]+2*w+int(d=='R') for q in names[:-1] for b in (0,1) for w,d,z in [combined[q,b]]))
cases,_=make_cases(json.loads((base/'nf-surgical.sites.json').read_bytes()),ids,T)
deck=(Scenario*len(cases))(*[Scenario(Config(*a),Config(*b),l,r) for a,b,l,r in cases])
dll=c.CDLL(str(root.parent/'phase_kernel.dll')); ip=c.POINTER(c.c_int)
dll.phases_neighbors.argtypes=[ip,c.c_int,c.POINTER(Scenario),c.c_int,c.c_int,c.c_int,ip,c.POINTER(Config),ip]
dll.phases_check.argtypes=[ip,c.c_int,c.POINTER(Scenario),c.c_int,c.c_int]
opt=(c.c_int*(4*n))();buf=(Config*len(deck))();ix=(c.c_int*len(deck))()
def live():return reachable(T,ids['k:64'])
def novelty(S):return sum(names[q].startswith(('new:','cut:','cb:')) for q in S)
seed=int(sys.argv[1]);rng=random.Random(seed);best=len(live());st=time.monotonic()
for e in range(10):
    S=live();rows=[2*q+b for q in S if not names[q].startswith('k:') for b in (0,1)];rng.shuffle(rows)
    moves=0
    for r in rows:
        if time.monotonic()-st>75:break
        if r//2 not in S:continue
        v=T[r];limit=dll.phases_neighbors(T,n,deck,len(deck),512,r,opt,buf,ix);assert limit>=0
        score=(len(S),novelty(S));choice=v
        for a in opt[:limit]:
            if a//4==v//4:continue
            T[r]=a
            cand=live();cost=len(cand),novelty(cand)
            if cost<score:score=cost;choice=a
        T[r]=choice
        if choice!=v:moves+=1;S=live()
    print(e,len(S),novelty(S),moves,flush=True)
    assert dll.phases_check(T,n,deck,len(deck),512)==-1
    lines=['#! start k:64']
    for q in sorted(S):
        for b in (0,1):
            a=T[2*q+b];lines.append(f"{names[q]} {b} {(a>>1)&1} {'R' if a&1 else 'L'} {names[a//4]}")
    (root/f'offgraph-{seed}.tm').write_bytes(('\n'.join(lines)+'\n').encode())
    if not moves or time.monotonic()-st>75:break

