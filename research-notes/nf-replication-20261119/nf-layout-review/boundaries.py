"""Reassemble the original AX block with balanced macro boundaries, then fold its testers."""
import json
import re
from pathlib import Path
from collections import Counter

out = Path(__file__).resolve().parent.parent/"nf187-source"
src = out.parent / "NF_AxCount_194/lean/upstream"
sites = json.loads((out/"nf192.sites.json").read_bytes())
root = "1010010"
assert [i for i,r in enumerate(sites) if r[0].startswith(root)] == list(range(40,2968))
leaf = {"inc":"CI","dec":"CD","br":"CB","cont":"CC"}
def term(s):
    if s.startswith("seq"):
        return defs[s]
    k,n = s[1:].split()
    return [leaf[k],int(n)]
defs = {}
for name,l,r in re.findall(r"def (seq\d+) : Code := \.seq \(([^)]+)\) \(([^)]+)\)",(src/"NumericalEmitterMacros.lean").read_text(encoding="utf8")):
    defs[name] = (term(l),term(r))
macro = {k:defs["seq"+str(i)] for k,i in {"push0":171,"push3":168,"push4":166,"push5":121,"read4":175,"read5":176,"imp":119,"witness":180,"clear4":224,"clear5":199}.items()}
macro["incTop"]=["CI",1]
macro["ap"]=macro["eqn"]=(macro["imp"],macro["incTop"])
batch = (src/"NumericalEmitterBatch.lean").read_text(encoding="utf8")
row = {int(i): [macro[t] for t in re.findall(r"\.(\w+)",ts)] for i,ts in re.findall(r"def tokens(\d+) : List Macro :=\s*\[([^\]]+)\]",batch)}
def bal(nodes):
    if len(nodes)==1:
        return nodes[0]
    middle = len(nodes)//2
    return bal(nodes[:middle]),bal(nodes[middle:])
def flatten(node,addr):
    if isinstance(node,list):
        return [[addr,*node]]
    return flatten(node[0],addr+"0")+flatten(node[1],addr+"1")
def make(rows):
    units=[macro["read5"]]+sum(rows,[])+[macro["clear4"],macro["clear5"]]
    return sites[:40]+flatten(bal(units),root)+sites[2968:]
from os.path import commonprefix
ptr=40+len(flatten(macro['read5'],''))
for i in [0,1,2,4,3,5,6,7,9]:
    n=sum(len(flatten(m,'')) for m in row[i]);seg=sites[ptr:ptr+n];p=commonprefix([r[0] for r in seg]);print(i,ptr,n,p,sum(r[0].startswith(p) for r in sites))
    ptr+=n
