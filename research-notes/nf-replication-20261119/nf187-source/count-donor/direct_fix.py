import ctypes as ct,sys,json
from pathlib import Path
out=Path(__file__).resolve().parent;sys.path.insert(0,str(out.parents[1]))
from phase_search import *
stem=sys.argv[1] if len(sys.argv)>1 else "onejump"
known=out/(stem+"-reuse-trimmed.tm")
nm,ind,kt=load_table(known)
sites=json.loads((out/(stem+(".live.json" if (out/(stem+".live.json")).exists() else ".sites.json"))).read_bytes())
cases,_=make_cases(sites,ind,kt)
names,ids,old=load_table(out.parents[1]/"nf-minus-scalar-189.tm");n=len(old)//2
convert=lambda x: (ids[nm[x[0]]],x[1],x[2])
cases=[(convert(a),convert(b),lo,hi) for a,b,lo,hi in cases]
failed=[i for i,c in enumerate(cases) if not python_check(old,c,512)]
print("fail",len(failed),flush=True)
deck=(Scenario*len(cases))(*[Scenario(Config(*a),Config(*b),l,h) for a,b,l,h in cases])
dll=ct.CDLL(str(out.parents[1]/"phase_kernel.dll"));ints=ct.POINTER(ct.c_int)
dll.phases_neighbors.argtypes=[ints,ct.c_int,ct.POINTER(Scenario),ct.c_int,ct.c_int,ct.c_int,ints,ct.POINTER(Config),ints]
T=(ct.c_int*(2*n))(*old);actions=(ct.c_int*(4*n))();buf=(Config*len(deck))();idx=(ct.c_int*len(deck))()
def traversed(c):
    a,b,l,h=c;used=set()
    for _ in range(512):
        q,p,t=a
        if not l<=p<h or q>=n:break
        used.add(2*q+(t>>p&1));a=step(old,a)
        if a==b:break
    return used
rows=set.intersection(*(traversed(cases[i]) for i in failed)) if failed else set()
for r in rows:
    count=dll.phases_neighbors(T,n,deck,len(deck),512,r,actions,buf,idx)
    if count>0:
        print("single fixes",names[r//2],r%2,count,list(actions[:count]),flush=True)
