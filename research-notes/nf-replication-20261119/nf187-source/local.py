import fused_source as f
from bisect import bisect_left
from functools import cache
from pathlib import Path
import json
out=f.out
def size(row):return sum(len(f.flatten(m,"")) for m in row)
ptr=40+size([f.macro["read5"]])
ranges={}
for i in [0,1,2,4,3,5,6,7,9]:
    n=size(f.row[i]);ranges[i]=(ptr,ptr+n);ptr+=n
lo1,hi1=ranges[1];lo7,hi7=ranges[7]
a=lo7+size(f.row[7][:7]);b=a+size(f.row[7][7:-7])
# A fixed global branch graph, directly from the original source.
# Pc mapping moves row7's inserted guard to the front of its extra block.
raw=f.sites
def fragment(start,end):
    s={p:(i,k,x) for i,(p,k,x) in enumerate(raw) if start<=i<end}
    def rec(p):
        if p in s:return s[p]
        if not any(x.startswith(p) for x in s):return None
        l,r=rec(p+"0"),rec(p+"1")
        return (l,r) if l is not None and r is not None else l if l is not None else r
    return rec("")
insert=(("guard","CD",3),(("restore","CI",3),fragment(a,b)))
from os.path import commonprefix
paths={p:(i,k,x) for i,(p,k,x) in enumerate(raw)}
control_prefix=commonprefix([raw[a][0],raw[b-1][0]])
from bisect import bisect_left
addresses=[p for p,k,x in raw]
def restrict(p):
    lo=bisect_left(addresses,p);hi=bisect_left(addresses,p+"2")
    if p==control_prefix:
        left=fragment(lo,a) if lo<a else None
        right=fragment(b,hi) if b<hi else None
        part=insert
        if left is not None:part=(left,part)
        if right is not None:part=(part,right)
        return part
    if lo1<=lo<hi<=hi1:
        return ((p+"D","CD",6),(p+"I","CI",6))
    if p in paths:
        i,k,x=paths[p]
        if i==a:return insert
        if lo1<=i<hi1 or a<i<b:return None
        return paths[p]
    l,r=restrict(p+"0"),restrict(p+"1")
    return (l,r) if l is not None and r is not None else l if l is not None else r
def lay(t,p):
    if len(t)==3:return [(p,*t)]
    return lay(t[0],p+"0")+lay(t[1],p+"1")
from itertools import product
import sys
pts=sys.argv[1:] or []
def pad(t,p):
    if len(t)!=3:t=(pad(t[0],p+"0"),pad(t[1],p+"1"))
    if p in pts:t=(((p+"D","CD",6),(p+"I","CI",6)),t)
    return t
rows=lay(pad(restrict(""),""),"")
idx={tag:i for i,(p,tag,k,x) in enumerate(rows)}
def reloc(i):
    if lo1<=i<hi1:return idx[hi1]
    if i==a:return idx["guard"]
    return idx[i]
cs=[]
for p,tag,k,x in rows:
    if isinstance(tag,str) and tag[-1:] in ("D","I"):cs.append(None);continue
    if tag=="guard":cs.append(("CD",3,idx[b],idx["restore"],False));continue
    if tag=="restore":cs.append(("CI",3,idx[a]));continue
    c=f.original_commands[tag]
    if c[0]=="CI":cs.append((k,x,reloc(c[2])))
    elif c[0]=="CD":
        re=lambda i:idx[i] if a<=tag<b and i==a else reloc(i)
        cs.append((k,x,re(c[2]),re(c[3]),c[4]))
    else:
        target=idx[a] if a<=tag<b and c[1]==a else reloc(c[1])
        cs.append(("J",target))
# Try every CB/CC count up to 15 without altering the address.
lookup={}
for i,(p,_,_,_) in enumerate(rows):
    for n in range(len(p)+1):lookup.setdefault(p[:n],i)
def plus(p):
    s=p.rstrip("1")
    return s[:-1]+"1" if s else ""
def cut(p,bit):return p.rstrip("1" if bit=="0" else "0")[:-1]
def skip(i):
    while cs[i] is None:i+=1
    return i
result=[];bad=[]
for i,((p,_,k,x),c) in enumerate(zip(rows,cs)):
    if k in ("CB","CC"):
        t=p
        for v in range(1,16):
            t=cut(t,"0" if k=="CB" else "1")
            if skip(lookup[plus(t) if k=="CB" else t])==c[1]:break
        else:bad.append((i,"jump"))
        x=v
    result.append([p,k,x])
calculated=f.commands(result)
for i,(c,want) in enumerate(zip(calculated,cs)):
    if want is None:
        assert (c[0]=="CI" and c[2]==i+1) or (c[0]=="CD" and c[2:]==(i+2,i+1,False))
    elif c[0]=="CD":
        if (c[0],c[1],skip(c[2]),skip(c[3]),c[4])!=want:bad.append((i,c,want))
    elif c[:-1]+(skip(c[-1]),)!=want:bad.append((i,c,want))
violations=[r for r in result if "000000" in r[0] or (r[1]=="CI" and r[0].endswith("00000"))]
print("row7 insertion edges",a,b,"bad",len(bad),bad[:10],"geometry",len(violations),violations[:2])
if not bad and not violations:(out/"nf-local.sites.json").write_bytes((json.dumps(result,separators=(",",":"))+"\n").encode())




