"""Check the exact F238-229 table by tracing every address up to, but excluding, the seam.

Usage with Python 3.10+:
python -B check_229.py <pinned reinhardt-287-336-milestones> <F238-229 directory>
The second argument defaults to the directory of this file.
"""
from collections import Counter
from functools import lru_cache
from hashlib import sha256
import json
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError("Run without -O")
here=Path(__file__).resolve().parent
if len(sys.argv) not in (2,3):
    raise SystemExit("usage: check_229.py PINNED_SOURCE [PACKAGE]")
src=Path(sys.argv[1]).resolve()
out=Path(sys.argv[2]).resolve() if len(sys.argv)>2 else here
def pinned(path,digest):
    data=path.read_bytes()
    assert sha256(data).hexdigest()==digest, path
    return data.decode()
manifest=pinned(src/"SHA256SUMS","8c71b4fdb79071ad58f500dcd5a1c74841126fa22cec70d8784eeb5d5f16e3c5")
for line in manifest.splitlines():
    if line.strip():
        digest,name=line.split()
        assert sha256((src/name).read_bytes()).hexdigest()==digest,name
sys.path.insert(0,str(src))
from build_reinhardt_dc import build_reinhardt_dc_dag
from cdag_vm import DAGBuilder
meta=json.loads((src/"nodc"/"reinhardt_nodc_meta.json").read_bytes())
assert meta["dc_mode"]=="none" and meta["trial"]==61
old,_=build_reinhardt_dc_dag(**{k:meta[k] for k in ("dc_mode","g_order","combine_p","use_a34j_1")},seed=61)
perm=meta["phys_reg"]
assert perm==[6,2,0,4,5,7,8,1,3]
plan=json.loads(pinned(out/"layout.json","868756e40082b8ddc177dc303664c8a701075dfb7d72c995a69e5a1092129059"))
assert plan["roots"]==[424] and len(plan["pairs"])==125
builder=DAGBuilder(9)
@lru_cache(None)
def make(i,expand=True):
    if i>=300:
        l,r=plan["pairs"][i-300]
        assert 0<=l<i and 0<=r<i
        return builder.node(make(l,False),make(r,False))
    if expand and i==272:
        return make(233)
    if expand and i==228:
        return make(424,False)
    n=old.nodes[i]
    if n.is_leaf:
        return builder.leaf(n.leaf)
    return builder.node(make(n.left,expand),make(n.right,expand))
dag=builder.build(make(old.root_id)).compact()
paths=[p for p,_ in dag.sites()]
expected=dag.to_rm_prog(inline_clr=True)
plain=dag.to_rm_prog(inline_clr=False)
print("sites",len(paths),"depth",max(map(len,paths)),"internal",len(dag.internal_node_ids()),"inlined",sum(x!=y for x,y in zip(expected,plain)))
print("expected",Counter(i.kind for i in expected),"halt PC",[i for i,v in enumerate(expected) if v.kind=="HALT"])
# Recover leaf order, subtrees and control flow independently of DAGBuilder,
# binary successor arithmetic and the source resolver.  Each prefix p labels
# a consecutive half-open interval [begin[p],end[p]) of instruction sites.
begin, end, leaves = {}, {}, []
def visit(i, path, replace):
    if replace and i == 272:
        i = 233
    if replace and i == 228:
        i, replace = 424, False
    begin[path] = len(leaves)
    if i >= 300:
        l, r = plan["pairs"][i - 300]
    elif old.nodes[i].is_leaf:
        leaves.append((path, old.nodes[i].leaf))
        end[path] = len(leaves)
        return
    else:
        l, r = old.nodes[i].left, old.nodes[i].right
    visit(l, path + "0", replace)
    visit(r, path + "1", replace)
    end[path] = len(leaves)

visit(old.root_id, "", True)
assert leaves == dag.sites()
assert len(paths) == 4823 and max(map(len, paths)) == 32
def resolve(pc, p, op):
    left = [p[:j] for j, b in enumerate(p) if b == "0"]
    right = [p[:j] for j, b in enumerate(p) if b == "1"]
    if op.kind == "inc":
        return "INC", op.reg, pc+1, -1
    if op.kind == "incContinue":
        return "INC", op.reg, begin[right[-op.depth]], -1
    if op.kind == "dec":
        return "DEC", op.reg, pc+1, end[left[-1]]
    if op.kind == "decCont1":
        return "DEC", op.reg, begin[right[-1]], end[right[-2]]
    if op.kind == "clrDec":
        return "DEC", op.reg, pc, pc+1
    if op.kind == "continueTo":
        return "JMP", -1, begin[right[-op.depth]], -1
    if op.kind == "breakTo":
        return "JMP", -1, end[left[-op.depth]], -1
    assert op.kind == "halt"
    return "HALT", -1, -1, -1

records = [resolve(i,p,op) for i,(p,op) in enumerate(leaves)]
assert records == [(v.kind, v.reg, v.nxt, v.zero) for v in plain]
for pc in (6,4722,4737,4795):
    assert records[pc] == ("JMP", -1, pc-1, -1)
    assert records[pc-1] == ("DEC", 5, pc, pc+1)
    records[pc] = records[pc-1]
assert records == [(v.kind, v.reg, v.nxt, v.zero) for v in expected]
print("independent interval resolver agrees at every site")
def action(token):
    if token=="---": return None
    return int(token[0]),{"L":-1,"R":1}[token[1]],int(token[2:])
def parse(text,n=None):
    rows=[list(map(action,line.split())) for line in text.splitlines() if line.strip()]
    assert all(len(row)==2 and all(not a or (a[0] in (0,1) and 0<=a[2]<(n or len(rows))) for a in row) for row in rows)
    return rows
t=parse(pinned(out/"machine.tbl","d16cf84ac81efef5d87dd8169f9d4b8e8df630b18b6b7d9a6b96200fb993ae8a"))
assert len(t)==229 and [(q,d) for q,row in enumerate(t) for d,a in enumerate(row) if not a]==[(44,0)]
def tnf(a):
    if a is None:return "0RZ"
    w,d,q=a
    label=chr(65+q) if q<25 else chr(97+q-25) if q<51 else f"[{q}]"
    return str(w)+("L" if d<0 else "R")+label
assert "_".join("".join(map(tnf,row)) for row in t)==pinned(out/"machine.tm","11dddd12a2132ee3f05dc6e7cd23c4249f807bfc1546824f6e29bbfa3ae4607e").strip()
assert t[1:7]==parse("""1R3 0L112
0R28 1L3
0R6 0R5
1R27 1L1
0R4 1L5
0R2 1R6""",229)
assert t[112]==[(1,-1,1),(1,-1,112)]
for start,target in ((7,112),(17,2)):
    for q in range(start,start+10):
        assert t[q]==[(0,-1,target if q==start else q-1),(1,-1,q)]
assert t[27:29]==[[(0,1,30),(1,1,27)],[(1,1,29),(1,1,28)]]

def frame(p,width):
    assert len(p)<=width
    return bytes([0]+[1]*6+[0])+bytes(int(c=="0") for c in p)+bytes([1])*(width-len(p))
def full(pc,width,regs,h):
    physical=[regs[perm.index(i)] for i in range(9)]
    bits=frame(paths[pc],width)+bytes(2)+b"".join(bytes([1])*(v+1)+bytes(1) for v in physical)
    return {h+8-i for i,b in enumerate(bits) if b}
def run(table,checks):
    q=h=0
    tape=set()
    for step in range(1,max(checks)+1):
        a=table[q][int(h in tape)]
        assert a,(step,q,h)
        w,d,q=a
        (tape.add if w else tape.discard)(h)
        h+=d
        if step in checks:
            x,y,ones=checks[step]
            assert (q,h,tape)==(x,y,ones),(step,q,h,tape^ones)
run(t,{19:(10,-7,set(range(-6,0))),7266:(36,-8,full(12,40,[0,2,3,0,0,0,0,6,0],-8)),71882:(36,-8,full(21,181,[2]+[0]*8,-8))})
print("blank tape passed at 19, 7266 and 71882")

def check(width):
    lookup={frame(p,width):i for i,p in enumerate(paths)}
    assert len(lookup)==len(paths)
    stats=Counter()
    maxima=Counter()
    touched=set()
    def leg(mem,q,k,outbound):
        name="outbound" if outbound else f"return{q}"
        for step in range(4096):
            if k==width:
                assert outbound and (8<=q<=16 or 18<=q<=26),(pc,q,k)
                maxima[name]=max(maxima[name],step)
                return ('select',q)
            assert -8<=k<width,(pc,q,k)
            if step and (q,k)==(36,0):
                maxima[name]=max(maxima[name],step)
                return ("root",lookup[bytes(mem)])
            touched.add((q,mem[k+8]))
            a=t[q][mem[k+8]]
            if not a:
                assert outbound and (q,mem[k+8])==(44,0)
                maxima[name]=max(maxima[name],step+1)
                return None
            mem[k+8],d,q=a
            k-=d
        raise AssertionError((pc,q,k))
    for raw,pc in lookup.items():
        mem=bytearray(raw)
        code=leg(mem,36,0,True)
        ins=records[pc]
        if code is None:
            got=("HALT",-1,-1,-1)
        elif code[0]=='root':
            code=code[1]
            assert mem==frame(paths[code],width)
            got=("JMP",-1,code,-1)
        else:
            code=code[1]
            assert 8<=code<=16 or 18<=code<=26
            dec=code>=18
            nxt=leg(mem.copy(),27,width-1,False)[1]
            zero=leg(mem.copy(),28,width-1,False)[1] if dec else -1
            got=("DEC" if dec else "INC",perm.index(code-(18 if dec else 8)),nxt,zero)
        assert got==ins,(pc,got,ins)
        stats[got[0]]+=1
    assert stats==Counter(INC=2852,DEC=1952,JMP=18,HALT=1)
    if width==32: assert maxima==Counter(outbound=84,return27=97,return28=95)
    print("width",width,stats,"maxima",dict(maxima),"distinct decoder arms",len(touched))
for width in sorted({max(map(len,paths)),40,64,181}):
    check(width)
