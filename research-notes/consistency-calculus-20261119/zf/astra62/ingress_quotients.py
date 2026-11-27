"""Enumerate decoder quotients, allowing either parent to supply each tape row."""
from pathlib import Path
import json,ctypes as c,sys,time
root=Path(__file__).resolve().parent
nf=root.parents[2]/'nf-replication-20261119';sys.path.insert(0,str(nf))
from phase_search import Config,Scenario
D=json.loads((root/'zf-walk-deck.json').read_bytes()); n=D['n']; v=D['table'];eligible=set(D['editable'])
lib=c.CDLL(str(nf/'phase_kernel.dll'))
lib.phases_check.argtypes=[c.POINTER(c.c_int),c.c_int,c.POINTER(Scenario),c.c_int,c.c_int]
cases=[]
for q,h,lo,hi,z,j,a,b,l,r in D['cases']:
    cases.append(Scenario(Config(q,h,lo+(hi<<32)),Config(z,j,a+(b<<32)),l,r))
full=(Scenario*len(cases))(*cases)
T=(c.c_int*(2*n))(*v)
assert lib.phases_check(T,n,full,len(full),512)==-1
reached=[[] for _ in range(n)]
for i,case in enumerate(cases):
    q,h,bs=case.begin.q,case.begin.h,case.begin.bits;seen=set()
    while True:
        seen.add(q);a=v[2*q+(bs>>h&1)];q=a//4
        bs=bs|(1<<h) if a&2 else bs&~(1<<h);h+=1 if a&1 else -1
        if (q,h,bs)==(case.end.q,case.end.h,case.end.bits):break
    for q in seen:reached[q].append(i)
def sample(x):
    if len(x)<=30:return x
    return [x[i*(len(x)-1)//29] for i in range(30)]
screen=[(Scenario*len(sample(x)))(*[cases[i] for i in sample(x)]) for x in reached]
options=[q for q in range(1,n) if all(r in eligible for r,a in enumerate(v) if a//4==q and r//2!=q) and reached[q]]
report=[];cnt=0;passed=0
for q in options:
    incoming=[r for r,a in enumerate(v) if a//4==q and r//2!=q]
    for u in range(n):
        if u==q:continue
        for pattern in range(1,16):
         for mask in range(4):
            ed={}
            for r in incoming:ed[r]=4*u+(v[r]%4^((pattern>>(2*(r%2)))&3))
            for b in (0,1):
                if mask>>b&1:
                    r=2*u+b;a=v[2*q+b];ed[r]=(4*u+a%4 if a//4==q else a)
            if any(r not in eligible and a!=v[r] for r,a in ed.items()):continue
            for r,a in ed.items():T[r]=a
            cnt+=1
            if lib.phases_check(T,n,screen[q],len(screen[q]),512)==-1 and (not mask or lib.phases_check(T,n,screen[u],len(screen[u]),512)==-1):
                passed+=1
                if lib.phases_check(T,n,full,len(full),512)==-1:
                    report.append(dict(q=q,u=u,mask=mask,pattern=pattern,edit=ed))
            for r in ed:T[r]=v[r]
out=dict(trials=cnt,screen_pass=passed,candidates=report,targets=len(options))
(root/'zf207-ingress-quotients.json').write_text(json.dumps(out,indent=2));print(cnt,passed,len(report),len(options))


