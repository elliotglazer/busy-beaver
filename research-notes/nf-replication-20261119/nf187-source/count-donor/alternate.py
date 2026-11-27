from pathlib import Path
from bisect import bisect_left
import json,sys
out=Path(__file__).resolve().parent
raw=json.loads((out.parents[1]/"NF_AxCount_194/source.sites.json").read_bytes())
paths=[r[0] for r in raw];lo,hi=2871,3138
d={p:(i,k,v) for i,(p,k,v) in enumerate(raw)}
def sub(p):
    a=bisect_left(paths,p);b=bisect_left(paths,p+"2")
    if lo<=a<b<=hi:
        return [(p,a,b)]
    if p in d or b<=lo or a>=hi:return []
    return sub(p+"0")+sub(p+"1")
cuts=sub("");print("maximal scalar blocks",cuts)
sys.path.insert(0,str(out.parent))
import fused_source as f
tokens="ZPPPZPPPAXXZ X ZPPPAXX".replace(" ","")
mac={"Z":"push0","P":"incTop","A":"push4","X":"ap"}
pos=lo; spans=[]
for t in tokens:
    n=len(f.flatten(f.macro[mac[t]],""));spans.append(range(pos,pos+n));pos+=n
assert pos==hi,(pos,hi)
def generate(which):
    sel={j for i in which for j in spans[i]}
    ids=[i for i in range(len(raw)) if i<lo or i>=hi or i in sel]
    tree={}
    for i in ids:
        p=raw[i][0];t=tree
        for v in p[:-1]:t=t.setdefault(v,{})
        t[p[-1]]=i
    new=[]
    def visit(t,p):
        if isinstance(t,int):new.append([p,*raw[t][1:]]);return
        if len(t)==1:visit(next(iter(t.values())),p);return
        for c in "01":visit(t[c],p+c)
    visit(tree,"")
    if any("000000" in p or (k=="CI" and p.endswith("00000")) for p,k,v in new):return None
    intervals={}
    for i,(p,k,v) in enumerate(new):
        for j in range(len(p)+1):
            s=p[:j]; intervals[s]=(intervals.get(s,(i,0))[0],i+1)
    for i,(p,k,v) in enumerate(new):
        if k not in ("CC","CB"):continue
        target=bisect_left(ids,g[ids[i]][-1]);bit="0" if k=="CB" else "1"
        opts=[intervals[p[:j]][bit=="0"]%len(new) for j in reversed(range(len(p))) if p[j]==bit]
        if target not in opts:return None
        if v>len(opts) or opts[v-1]!=target:new[i][2]=opts.index(target)+1
    cmds=f.commands(new)
    for i,old in enumerate(ids):
        c=g[old]
        if c[0]=="CD":expected=c[:2]+(bisect_left(ids,c[2]),bisect_left(ids,c[3]),c[4])
        else:expected=c[:-1]+(bisect_left(ids,c[-1]),)
        if cmds[i]!=expected:return None
    return new
g=f.commands(raw)
if __name__=="__main__":
    which=list(map(int,sys.argv[1].split(",")))
    result=generate(which)
    if result is None:print("layout fails");sys.exit(1)
    (out/"alt.sites.json").write_bytes((json.dumps(result,separators=(",",":"))+"\n").encode())
    print("selected",which,"macros","".join(tokens[i] for i in which),"sites",len(result))
