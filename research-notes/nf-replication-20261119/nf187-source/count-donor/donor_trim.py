"""Context-check graph donor rewrites on all phase scenarios of the fused source."""
from pathlib import Path
import ctypes as ct,sys,json,random
out=Path(__file__).resolve().parent
sys.path.insert(0,str(out.parents[1]))
from phase_search import load_table,make_cases,reachable,Scenario,Config
stem=sys.argv[1] if len(sys.argv)>1 else "nf-fused"
variant=sys.argv[2] if len(sys.argv)>2 else stem
names,ids,original=load_table(out/(variant+".tm"))
source=json.loads((out/(stem+(".live.json" if (out/(stem+".live.json")).exists() else ".sites.json"))).read_bytes())
cases,_=make_cases(source,ids,original)
deck=(Scenario*len(cases))(*[Scenario(Config(*a),Config(*b),l,h) for a,b,l,h in cases])
dll=ct.CDLL(str(out.parents[1]/"phase_kernel.dll"))
ints=ct.POINTER(ct.c_int)
dll.phases_neighbors.argtypes=[ints,ct.c_int,ct.POINTER(Scenario),ct.c_int,ct.c_int,ct.c_int,ints,ct.POINTER(Config),ints]
dll.phases_check.argtypes=[ints,ct.c_int,ct.POINTER(Scenario),ct.c_int,ct.c_int]
n=len(original)//2
T=(ct.c_int*(2*n))(*original)
opts=(ct.c_int*(4*n))();buffer=(Config*len(deck))();indices=(ct.c_int*len(deck))()
start=ids["k:64"]
def save(live):
    lines=["#! start k:64"]
    for q in sorted(live):
        for b in (0,1):
            a=T[2*q+b];lines.append(f"{names[q]} {b} {(a>>1)&1} {'R' if a&1 else 'L'} {names[a//4]}")
    (out/("nf-trimmed.tm" if stem=="nf-fused" else variant+"-trimmed.tm")).write_bytes(("\n".join(lines)+"\n").encode())
rng=random.Random(187)
for epoch in range(12):
    live=reachable(T,start)
    before=len(live)
    rows=[2*q+b for q in live if not names[q].startswith("k") for b in (0,1)]
    rng.shuffle(rows)
    for row in rows:
        if row//2 not in live:continue
        old=T[row]
        if old//4 not in live or names[old//4].startswith("k"):continue
        count=dll.phases_neighbors(T,n,deck,len(deck),512,row,opts,buffer,indices)
        best=len(live);choice=old
        for a in opts[:count]:
            if a//4 not in live or a//4==old//4:continue
            T[row]=a
            size=len(reachable(T,start))
            if size<best:best=size;choice=a
        T[row]=choice
        if choice!=old:
            live=reachable(T,start)
    assert dll.phases_check(T,n,deck,len(deck),512)==-1
    save(live)
    print(epoch,before,len(live),flush=True)
    if before==len(live):break




