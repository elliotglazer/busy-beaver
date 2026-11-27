"""Compile a prefix tree using literal old donor transitions and reusable pure scans."""
from pathlib import Path
from collections import defaultdict,Counter
from functools import cache
import json,sys
out=Path(__file__).resolve().parent
lines=(out.parents[1]/"nf-minus-scalar-189.tm").read_text().splitlines()
T={}
for line in lines[1:]:
    q,b,w,d,z=line.split(); T[q,int(b)]=(int(w),d,z)
def tree(rows):
    root={}
    for p,k,x in rows:
        t=root
        for b in p[:-1]:
            t=t.setdefault(int(b),{})
        t[int(p[-1])]=(k,x)
    def freeze(t):
        return (freeze(t[0]),freeze(t[1])) if isinstance(t,dict) else t
    return freeze(root)
def leaf(t): return isinstance(t[0],str)
old=tree(json.loads((out.parents[1]/"nf-minus-scalar.sites.json").read_bytes()))
stem=sys.argv[1] if len(sys.argv)>1 else "nf-fused"
new=tree(json.loads((out/(stem+".sites.json")).read_bytes()))
donors=defaultdict(Counter)
edges=defaultdict(Counter)
def walk(t,q):
    donors[t][q]+=1
    if leaf(t): return
    for bit in (0,1):
        arc=T[q,bit]
        edges[(bit,t[bit])][arc]+=1
        if arc[:2]==(bit,"R") and arc[2]!="halt":
            walk(t[bit],arc[2])
walk(old,"d:0")
def assemble(wanted):
    tab=T.copy()
    fresh=0
    states={(T[q,0],T[q,1]):q for q,b in T if b==0 and q!="d:0"}
    def state(arcs):
        nonlocal fresh
        if arcs not in states:
            q=f"new:{fresh}";fresh+=1;states[arcs]=q;tab[q,0],tab[q,1]=arcs
        return states[arcs]
    selectors=["k:22","k:25","k:51","k:32","k:48","k:55","k:60","k:33","k:36"]
    def fixed(q,a,b):
        tab[q,0],tab[q,1]=a,b
        return q
    @cache
    def cutback(k,kind):
        if k==0:
            if kind=="CC":return "k:2"
            return fixed("cb:advance",(1,"R","k:6"),(0,"L","cb:advance"))
        q=f"cut:{kind}:{k}"
        nxt=cutback(k-1,kind)
        return fixed(q,(0,"L",q if kind=="CC" else nxt),(0,"L",nxt if kind=="CC" else q))
    @cache
    def arithmetic(k,x):
        enter="k:49" if k=="CI" else "k:24"
        pivot="k:64" if k=="CI" else "k:0"
        bounce=state(((0,"R",enter),(1,"R",enter)))
        end=state(((0,"L",bounce),(0,"R",pivot)))
        return state(((0,"R",end),(0,"R",selectors[x])))
    @cache
    def emit(t):
        if leaf(t):return arithmetic(*t)
        return state(tuple(edge(t[b],b) for b in (0,1)))
    def edge(t,b):
        if leaf(t) and t[0] in ("CB","CC"):
            k,x=t
            if k=="CB" and x==0 and b==0:return (1,"R","k:6")
            return (0,"L",cutback(x-int(b==(k=="CC")),k))
        return (b,"R",emit(t))
    def aligned(t,o,q):
        if t==o:return q
        if leaf(t) or leaf(o):return emit(t)
        arcs=[]
        for b in (0,1):
            arc=T[q,b]
            if t[b]==o[b]:arcs.append(arc)
            elif arc[:2]==(b,"R") and not leaf(o[b]) and not leaf(t[b]):
                arcs.append((b,"R",aligned(t[b],o[b],arc[2])))
            else:arcs.append(edge(t[b],b))
        return state(tuple(arcs))
    q=aligned(wanted,old,"d:0")
    tab["d:0",0],tab["d:0",1]=tab[q,0],tab[q,1]
    seen=set();todo=["k:64"]
    while todo:
        q=todo.pop()
        if q=="halt" or q in seen:continue
        seen.add(q);todo.extend(tab[q,b][2] for b in (0,1))
    return "\n".join(["#! start k:64"]+[f"{q} {b} {w} {d} {z}" for q in sorted(seen) for b in (0,1) for w,d,z in [tab[q,b]]])+"\n"
assert assemble(old).encode()==(out.parents[1]/"nf-minus-scalar-189.tm").read_bytes()
result=assemble(new)
(out/(stem+".tm")).write_bytes(result.encode())
print((len(result.splitlines())-1)//2)




