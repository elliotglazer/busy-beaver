"""Reassemble the original AX block with balanced macro boundaries, then fold its testers."""
import json
import re
from pathlib import Path
from collections import Counter

out = Path(__file__).resolve().parent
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
original=[row[i] for i in (0,1,2,4,3,5,6,7,9)]
check=make(original)
def commands(source):
    first={}
    for i,(p,_,_) in enumerate(source):
        for n in range(len(p)+1):
            first.setdefault(p[:n],i)
    def cut(p,bit):
        return p.rstrip("1" if bit=="0" else "0")[:-1]
    def plus(p):
        p=p.rstrip("1")
        return p[:-1]+"1" if p else ""
    cs=[]
    for p,k,x in source:
        if k=="CI":
            cs.append((k,x,first[plus(p)]))
        elif k=="CD":
            cs.append((k,x,first[plus(cut(p,"0"))],first[plus(p)],p.endswith("1")))
        else:
            for _ in range(x):
                p=cut(p,"0" if k=="CB" else "1")
            cs.append(("J",first[plus(p) if k=="CB" else p]))
    return cs
original_commands=commands(sites)
assert commands(check)==original_commands
prefix,suffix=row[1][:7],row[1][7:]
assert row[7][:7]==prefix and row[7][-7:]==suffix
conditional=(["CD",3],(["CI",3],bal(row[7][7:-7])))
fused=prefix+[conditional]+suffix
# Final K can be selected from an earlier batch with identical a,b.
result=make([row[0],fused,row[2],row[3],row[5],row[6],row[9],row[4]])
assert len(result)==2767
assert [(a,x) for a,k,x in result if k=="CD" and a.endswith("1")]==[("10101100111",5)]
(out/"nf-fused.sites.json").write_bytes((json.dumps(result,separators=(",",":"))+"\n").encode())
print(len(result),max(len(r[0]) for r in result),Counter(r[1] for r in result))


def relocate(pc):
    if pc < 40:
        return pc
    if pc >= 2968:
        return pc-322
    if pc == 40:
        return 40
    raise AssertionError(("unexpected interior outer jump",pc))
def moved(c):
    if c[0]=="CI":
        return c[:2]+(relocate(c[2]),)
    if c[0]=="CD":
        return c[:2]+(relocate(c[2]),relocate(c[3]),c[4])
    return ("J",relocate(c[1]))
new_commands=commands(result)
for pc in [*range(40),*range(2968,3089)]:
    assert new_commands[relocate(pc)]==moved(original_commands[pc])
from functools import lru_cache
def constrained(units):
    # Protect the six-zero left margin and five-zero arithmetic restart.
    @lru_cache(None)
    def fits(i,zeros):
        return all("000000" not in "0"*zeros+p and not(k=="CI" and ("0"*zeros+p).endswith("00000")) for p,k,x in flatten(units[i],""))
    @lru_cache(None)
    def build(i,j,zeros,height):
        if j==i+1:
            return units[i] if fits(i,zeros) and max(len(p) for p,_,_ in flatten(units[i],""))<=height else None
        if not height or zeros>=5 or j-i>2**height:return None
        for k in sorted(range(i+1,j),key=lambda k:abs(2*k-i-j)):
            a=build(i,k,zeros+1,height-1)
            if a is None:continue
            b=build(k,j,0,height-1)
            if b is not None:return (a,b)
        return None
    return build(0,len(units),1,31-len(root))
units=[macro["read5"]]+sum([row[0],fused,row[2],row[3],row[5],row[6],row[9],row[4]],[])+[macro["clear4"],macro["clear5"]]
candidate=constrained(units)
if candidate:
    result=sites[:40]+flatten(candidate,root)+sites[2968:]
    assert commands(result)==new_commands
    (out/"nf-fused.sites.json").write_bytes((json.dumps(result,separators=(",",":"))+"\n").encode())
    print("constrained",len(result),max(len(r[0]) for r in result))
else: raise ValueError("no constrained layout")
