"""Permute substitution-register names locally within ordinary NF192 row families."""
import json,sys,hashlib
from pathlib import Path
import fused_source as f
out=f.out
sites=[r[:] for r in f.sites]
rownums=[0,1,2,4,3,5,6,7,9]
def span(rt):return sum(len(f.flatten(t,"")) for t in rt)
ptr=40+span([f.macro["read5"]]);ranges={}
for i in rownums:
    ranges[i]=range(ptr,ptr+span(f.row[i]));ptr+=len(ranges[i])
for choice in sys.argv[1].split("_"):
    i=int(choice[0]);assert i in (1,2,3,4,5,6,7,9)
    perm=dict(zip((3,4,5),map(int,choice[1:])))
    assert set(perm.values())=={3,4,5}
    for j in ranges[i]:
        if sites[j][1] in ("CI","CD") and sites[j][2] in perm:sites[j][2]=perm[sites[j][2]]
stem="nf-renamed"
(out/(stem+".sites.json")).write_bytes((json.dumps(sites,separators=(",",":"))+"\n").encode())
