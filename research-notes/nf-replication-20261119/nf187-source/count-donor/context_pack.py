"""Use context-sensitive old decoder arcs only where every suffix phase actually matches."""
import sys,json
from functools import cache
from pathlib import Path
out=Path(__file__).resolve().parent
sys.path.insert(0,str(out.parents[1]))
from phase_search import make_cases,load_table
import price
stem=price.stem
sites=json.loads((out/(stem+".sites.json")).read_bytes())
names,ids,current=load_table(out/(stem+".tm"))
cases,_=make_cases(sites,ids,current)
by_prefix={}
cursor=0
for p,k,x in sites:
    count=3 if k in ("CI","CD") else 1
    for c in cases[cursor:cursor+count]:
        begin,end,lo,hi=c
        for i in range(1,len(p)+1):by_prefix.setdefault(p[:i],[]).append((begin[2],names[end[0]],end[1],end[2],lo,hi))
    cursor+=count+(k=="CB" or k=="CD" and p.endswith("00000"))
def valid(p,arc):
    for bits,qend,hend,tend,lo,hi in by_prefix[p]:
        head=16+len(p)-1
        q=""
        for tick in range(512):
            if head<lo or head>=hi:return False
            if tick:
                if q in ("halt","d:0"):return False
                w,d,q=price.T[q,(bits>>head)&1]
            else:w,d,q=arc
            bits=bits|1<<head if w else bits&~(1<<head)
            head+=1 if d=="R" else -1
            if (q,head,bits)==(qend,hend,tend):break
        else:return False
    return True
# Reuse the validated fixed fallback blocks and arithmetic interface.
tab={}
for ln in (out/(stem+".tm")).read_text().splitlines()[1:]:
    q,b,w,d,z=ln.split();tab[q,int(b)]=int(w),d,z
tab.update(price.T)
static=tab.copy()
reverse={(tab[q,0],tab[q,1]):q for q,b in tab if b==0 and q!="d:0"}
def state(a):
    if a not in reverse:
        q="newvalid:"+str(len(reverse));reverse[a]=q;tab[q,0],tab[q,1]=a
    return reverse[a]
def pure_leaf(k,x,b):
    if k in ("CB","CC"):
        if k=="CB" and x==0 and b==0:return (1,"R","k:6")
        remaining=x-int(b==(k=="CC"))
        target=f"cut:{k}:{remaining}" if remaining else "k:2" if k=="CC" else "cb:advance"
        return (0,"L",target)
    sel=["k:22","k:25","k:51","k:32","k:48","k:55","k:60","k:33","k:36"][x]
    en="k:49" if k=="CI" else "k:24";pivot="k:64" if k=="CI" else "k:0"
    bu=state(((0,"R",en),(1,"R",en)))
    end=state(((0,"L",bu),(0,"R",pivot)))
    return (b,"R",state(((0,"R",end),(0,"R",sel))))
def build(t,p):
    b=int(p[-1])
    for arc,_ in price.edges[b,t].most_common():
        if valid(p,arc):return arc
    if price.leaf(t):return pure_leaf(*t,b)
    return b,"R",state(tuple(build(t[v],p+str(v)) for v in (0,1)))
for b in (0,1):tab["d:0",b]=build(price.new[b],str(b))
seen=set();todo=["k:64"]
while todo:
    q=todo.pop()
    if q=="halt" or q in seen:continue
    seen.add(q);todo.extend(tab[q,b][2] for b in (0,1))
lines=["#! start k:64"]+[f"{q} {b} {w} {d} {z}" for q in sorted(seen) for b in (0,1) for w,d,z in [tab[q,b]]]
(out/(stem+"-reuse.tm")).write_bytes(("\n".join(lines)+"\n").encode())
print("reused",len(seen))



