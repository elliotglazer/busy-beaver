"""Finite register abstraction from the first AX frame of the minus-scalar donor."""
import json,sys
from pathlib import Path
from collections import deque,Counter
out=Path(__file__).resolve().parent
sys.path.insert(0,str(out.parent));import fused_source as f
rows=json.loads((out.parents[1]/"nf-ordinary.sites.json").read_bytes())
g=f.commands(rows)
def analyze(K=4):
    top=(1<<(K+1))-1;high=1<<K
    per=[None]*len(g);per[40]=(top,1,1,4,1,1,1,1,1);work=deque([40])
    while work:
        i=work.popleft();v=per[i];c=g[i]
        def add(j,r=None,s=None):
            if r==0:s=top
            result=v if r is None else v[:r]+(s,)+v[r+1:]
            old=per[j]
            nxt=result if old is None else tuple(a|b for a,b in zip(old,result))
            if nxt!=old:per[j]=nxt;work.append(j)
        if c[0]=="CI":
            _,r,j=c;h=v[r];add(j,r,((h<<1)&top)|(h&high))
        elif c[0]=="CD":
            _,r,z,p,halt=c;h=v[r]
            if h&1 and not halt:add(z,r,1)
            if h&~1:add(p,r,(h>>1)|(h&high))
        else:add(c[-1])
    return per
per=analyze()
dead=[i for i,v in enumerate(per) if v is None]
branches=Counter()
for i,c in enumerate(g):
    if c[0]=="CD" and per[i] is not None:
        h=per[i][c[1]];branches["both" if h&1 and h&~1 else "zero" if h==1 else "positive"]+=1
print("dead",len(dead),dead,"CD feasible",branches)

