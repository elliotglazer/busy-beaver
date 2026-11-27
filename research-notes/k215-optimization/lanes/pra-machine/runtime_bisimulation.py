from pathlib import Path
import json
from collections import defaultdict
from blank_initializer import read_table
P=Path(__file__).parent
T=read_table(P/'pa-cd2safe-allocated100/repaired.native.tm')
qs=sorted({q for q,b in T});part={q:0 for q in qs};part[254]=-1
rounds=0
while True:
    signatures={};nxt={254:-1}
    for q in qs:
        sig=tuple((w,d,part[n])for b in(0,1)for w,d,n in[T[q,b]])
        if sig not in signatures:signatures[sig]=len(signatures)
        nxt[q]=signatures[sig]
    rounds+=1
    if nxt==part:break
    part=nxt
clusters=defaultdict(list)
for q in qs:clusters[part[q]].append(q)
print(json.dumps({'states':len(qs),'quotient':len(clusters),'rounds':rounds,'nontrivial':[v for v in clusters.values()if len(v)>1]},indent=2))
