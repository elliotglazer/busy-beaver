import json,bisect
from pathlib import Path
out=Path(__file__).resolve().parent
s=json.loads((out.parents[1]/"nf-minus-scalar.sites.json").read_bytes());paths=[p for p,_,_ in s]
for i in (742,743,744,745):
 p=paths[i]
 print(i,[(n,bisect.bisect_left(paths,p[:j]+"2")) for n,j in enumerate([j for j in reversed(range(len(p))) if p[j]=="0"],1)][:4])
