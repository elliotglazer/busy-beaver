import sys,json,bisect
from pathlib import Path
out=Path(__file__).resolve().parent
sys.path.insert(0,str(out.parent))
import fused_source as f
base=json.loads((out.parents[1]/"nf-ordinary.sites.json").read_bytes())
original=f.commands(base)
modes=sys.argv[1] if len(sys.argv)>1 else "cc"
begins=(569,2628)
actions=dict(zip(begins,modes))
live=[i for i in range(len(base)) if i not in [570,571,2629,2630]]
keep=[];raw=[r[:] for r in base]
for i,row in enumerate(raw):
    start=next((s for s in begins if s<=i<s+3),None)
    if start is None:keep.append(i);continue
    mode=actions[start]
    if mode=="d":continue                    # drop identity block entirely
    if mode=="o":keep.append(i);continue      # retain source
    if mode=="j":                             # jump over existing dormant children
        if i==start:row[1:]=["CB",1]
        keep.append(i);continue
    assert mode=="c"                          # compress identity to one no-op jump
    if i==start:
        row[1:]=["CB",0];keep.append(i)
tree={}
for i in keep:
    *bits,last=raw[i][0];t=tree
    for b in bits:t=t.setdefault(b,{})
    t[last]=i
rows=[]
def visit(t,p):
    if isinstance(t,int):rows.append([p,*raw[t][1:]]);return
    if len(t)==1:visit(next(iter(t.values())),p);return
    for b in "01":visit(t[b],p+b)
visit(tree,"")
if any("000000" in p or k=="CI" and p.endswith("00000") for p,k,x in rows):sys.exit("geometry")
bounds={}
for i,(p,k,x) in enumerate(rows):
    for j in range(len(p)+1):
        s=p[:j];bounds[s]=(bounds.get(s,(i,0))[0],i+1)
def dest(pc):return bisect.bisect_left(keep,pc)
for i,old in enumerate(keep):
    p,k,x=rows[i]
    if k not in ("CB","CC"):continue
    if old in begins and actions[old]!="o":
        target=dest(old+3)
    else:target=dest(original[old][-1])
    if k=="CB" and (i+1)%len(rows)==target:
        rows[i][2]=0;continue
    bit="0" if k=="CB" else "1"
    opts=[bounds[p[:j]][bit=="0"]%len(rows) for j in reversed(range(len(p))) if p[j]==bit]
    if target not in opts:sys.exit("no jump")
    if not x or x>len(opts) or opts[x-1]!=target:rows[i][2]=opts.index(target)+1
cs=f.commands(rows)
for i,old in enumerate(keep):
    if old in begins and actions[old]!="o":want=("J",dest(old+3))
    else:
        c=original[old]
        want=(c[:2]+(dest(c[2]),dest(c[3]),c[4])) if c[0]=="CD" else c[:-1]+(dest(c[-1]),)
    assert want==cs[i],(i,old,cs[i],want)
for suffix,data in [("sites",rows),("live",[rows[i] for i,j in enumerate(keep) if j in live])]:
    (out/("support."+suffix+".json")).write_bytes((json.dumps(data,separators=(",",":"))+"\n").encode())
print(modes,len(rows))
