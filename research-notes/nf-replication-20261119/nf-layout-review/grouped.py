from pathlib import Path
import sys,json,ctypes as c,random,time
root=Path(__file__).resolve().parent
base=root.parent/'nf187-source'
sys.path.insert(0,str(root.parent))
from phase_search import load_table,make_cases,reachable,Config,Scenario
def raw(p):
    return { (q,int(b)):(int(w),d,z) for line in p.read_text().splitlines() if not line.startswith('#') for q,b,w,d,z in [line.split()] }
start=raw(root.parent/'nf-surgical-202-candidate-seed1872.tm')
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
cases,_=make_cases(json.loads((root.parent/'nf-surgical-2773.sites.json').read_bytes()),ids,T)
deck=(Scenario*len(cases))(*[Scenario(Config(*a),Config(*b),l,r) for a,b,l,r in cases])
dll=c.CDLL(str(root.parent/'phase_kernel.dll')); ip=c.POINTER(c.c_int)
dll.phases_neighbors.argtypes=[ip,c.c_int,c.POINTER(Scenario),c.c_int,c.c_int,c.c_int,ip,c.POINTER(Config),ip]
dll.phases_check.argtypes=[ip,c.c_int,c.POINTER(Scenario),c.c_int,c.c_int]
opt=(c.c_int*(4*n))();buf=(Config*len(deck))();ix=(c.c_int*len(deck))()
def live():return reachable(T,ids['k:64'])
def novelty(S):return sum(names[q].startswith(('new:','cut:','cb:')) for q in S)
import itertools
rng=random.Random(202187); S=live();stamp=time.monotonic();tried=0
for epoch in range(3):
    changed=0; order=[q for q in S if not names[q].startswith('k:') and names[q]!='d:0'];rng.shuffle(order)
    for q in order:
        if q not in S:continue
        rows=[r for r,a in enumerate(T) if a//4==q and r//2 in S and r//2!=q and not names[r//2].startswith('k:')]
        if not 1<=len(rows)<=12:continue
        if any(a//4==q and names[r//2].startswith('k:') for r,a in enumerate(T)):continue
        opts=[]
        for r in rows:
            count=dll.phases_neighbors(T,n,deck,len(deck),512,r,opt,buf,ix)
            avail=[a for a in opt[:count] if a//4 in S and a//4!=q]
            rng.shuffle(avail); opts.append(avail)
            if not avail:break
        if any(not x for x in opts):continue
        prev=[T[r] for r in rows]
        for actions in itertools.islice(itertools.product(*opts),1000):
            tried+=1
            for r,a in zip(rows,actions):T[r]=a
            if dll.phases_check(T,n,deck,len(deck),512)==-1:
                S=live();changed+=1;print('removed',names[q],len(S),flush=True);break
            for r,a in zip(rows,prev):T[r]=a
    if not changed:break
lines=['#! start k:64']
for q in sorted(S):
    for b in (0,1):
        a=T[2*q+b];lines.append(f"{names[q]} {b} {(a>>1)&1} {'R' if a&1 else 'L'} {names[a//4]}")
(root/'joint-options.tm').write_bytes(('\n'.join(lines)+'\n').encode())
print('tried',tried,'states',len(S))
