"""Price ordinary B=((q q)q) by suppressing three increments before two applications."""
import sys,json,bisect
from pathlib import Path
out=Path(__file__).resolve().parent
sys.path.insert(0,str(out.parent))
import fused_source as f
rows=json.loads((out.parents[1]/"nf-minus-scalar.sites.json").read_bytes())
g=f.commands(rows)
for i in range(743,746):assert rows[i][1:]==["CI",1]
keep=[i for i in range(len(rows)) if i not in (743,744,745)]
root={}
for i in keep:
    s=rows[i][0];p=root
    for c in s[:-1]:p=p.setdefault(c,{})
    p[s[-1]]=i
new=[]
def visit(t,p):
    if isinstance(t,int):new.append([p,*rows[t][1:]]);return
    if len(t)==1:visit(next(iter(t.values())),p);return
    for b in "01":visit(t[b],p+b)
visit(root,"")
if any("000000" in p or k=="CI" and p.endswith("00000") for p,k,x in new):sys.exit("geometry")
bounds={}
for i,(p,k,x) in enumerate(new):
    for j in range(len(p)+1):
        s=p[:j];bounds[s]=(bounds.get(s,(i,0))[0],i+1)
rel=lambda i:bisect.bisect_left(keep,i)
for i,old in enumerate(keep):
    p,k,x=new[i]
    if k not in ("CB","CC"):continue
    target=rel(g[old][-1]);bit="0" if k=="CB" else "1"
    opts=[bounds[p[:j]][bit=="0"]%len(new) for j in reversed(range(len(p))) if p[j]==bit]
    assert target in opts
    if x>len(opts) or opts[x-1]!=target:new[i][2]=opts.index(target)+1
cs=f.commands(new)
for i,j in enumerate(keep):
    c=g[j]
    expected=c[:2]+(rel(c[2]),rel(c[3]),c[4]) if c[0]=="CD" else c[:-1]+(rel(c[-1]),)
    assert cs[i]==expected
(out/"drop3.sites.json").write_bytes((json.dumps(new,separators=(",",":"))+"\n").encode())
print("sites",len(new))
