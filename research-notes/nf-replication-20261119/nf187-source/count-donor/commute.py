import json
from pathlib import Path
from collections import Counter,defaultdict
out=Path(__file__).resolve().parent
rs=json.loads((out.parents[1]/"nf-minus-scalar.sites.json").read_bytes())
idx={p:i for i,(p,k,x) in enumerate(rs)}
pairs=defaultdict(list)
for p,i in idx.items():
    if p.endswith("0") and (p[:-1]+"1") in idx:
        j=idx[p[:-1]+"1"];a,b=rs[i],rs[j]
        if a[1]==b[1]=="CI" and a[2]!=b[2]:
            pairs[a[2],b[2]].append(i)
print({k:len(v) for k,v in pairs.items()})
import sys
sys.path.insert(0,str(out.parent))
import fused_source as f
prog=f.commands(rs);incoming=defaultdict(set)
for i,c in enumerate(prog):
    for j in c[2:4] if c[0]=="CD" else [c[-1]]:incoming[j].add(i)
pairs=defaultdict(list)
for i in range(len(rs)-1):
    a,b=rs[i],rs[i+1]
    if a[1]==b[1]=="CI" and a[2]!=b[2] and incoming[i+1]=={i}:
        pairs[a[2],b[2]].append(i)
print({k:len(v) for k,v in pairs.items()})
selected=sys.argv[1:] or ["61"]
for key,positions in pairs.items():
    code="".join(str(v) for v in key)
    for i in positions:
        row=sum(i>=x for x in (40,400,724,1253,1538,1823,2214,2498,2871,3054))
        if code in selected or code+"-"+str(row) in selected:
            rs[i][2],rs[i+1][2]=rs[i+1][2],rs[i][2]
(out/"flip.sites.json").write_bytes((json.dumps(rs,separators=(",",":"))+"\n").encode())
