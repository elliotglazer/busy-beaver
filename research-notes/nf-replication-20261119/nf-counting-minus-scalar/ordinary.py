from pathlib import Path
import json,sys,hashlib
out=Path(__file__).resolve().parent
base=out.parent/"NF_AxCount_194"
sys.path.insert(0,str(base))
from verify import register_program
old=json.loads((out/"cut.sites.json").read_bytes())
ends=[40,400,724,1253,1436,1720,2093,2360,2645,3036,3321]
order=[0,1,2,9,7,8,4,5,6,3]
lo=40+sum(ends[r+1]-ends[r] for r in order[:8])
hi=lo+ends[7]-ends[6]
assert (lo,hi)==(2871,3138) or hi==3321-183
lo,hi=746,836
ids=list(range(lo))+list(range(hi,len(old)))
def rel(i): return i if i<lo else max(lo,i-hi+lo)
tree={}
for i in ids:
    p=old[i][0]; t=tree
    for b in p[:-1]:t=t.setdefault(b,{})
    t[p[-1]]=i
new=[]
def visit(t,p):
    if isinstance(t,int):new.append([p,*old[t][1:]]);return
    if len(t)==1:visit(next(iter(t.values())),p);return
    for b in "01":visit(t[b],p+b)
visit(tree,"")
graph=register_program(old)
interval={}
for i,(p,k,x) in enumerate(new):
    for j in range(len(p)+1):
        s=p[:j]; interval[s]=(interval.get(s,(i,0))[0],i+1)
for i,(p,k,x) in enumerate(new):
    if k not in ("CC","CB"):continue
    target=rel(graph[ids[i]][2][0]);bit="0" if k=="CB" else "1"
    opts=[(interval[p[:j]][bit=="0"])%len(new) for j in reversed(range(len(p))) if p[j]==bit]
    assert target in opts,(i,p,k,target)
    if x>len(opts) or opts[x-1]!=target:new[i][2]=opts.index(target)+1
after=register_program(new)
for j,i in enumerate(ids):
    op,x,arcs=graph[i]
    assert all(t<=lo or t>=hi for t in arcs),(i,arcs)
    assert after[j]==(op,x,tuple(map(rel,arcs))),(i,graph[i],after[j])
    if op=="CD":assert old[i][0][-1]==new[j][0][-1]
(out/"ordinary.sites.json").write_text(json.dumps(new,separators=(",",":"))+"\n",encoding="ascii",newline="\n")
print(lo,hi,len(new),sum(new[j][2]!=old[i][2] for j,i in enumerate(ids)),sum(new[j][0]!=old[i][0] for j,i in enumerate(ids)))

