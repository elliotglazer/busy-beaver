"""Regenerate the Reinhardt table and verify the transfer from maxilism's 287.
Python 3.10+. Run with the path to the pinned reinhardt-287-336-milestones.
Pass --emit EMPTY-DIRECTORY to also save the two regenerated encodings.
"""
from collections import Counter
from functools import lru_cache
from hashlib import sha256
from pathlib import Path
import argparse
import json
import sys

if not __debug__:
    raise RuntimeError("Verification requires assertions enabled")

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("source", type=Path)
parser.add_argument("--emit", type=Path)
opt = parser.parse_args()
src = opt.source.resolve()
here = Path(__file__).resolve().parent
manifest = (src / "SHA256SUMS").read_bytes()
assert sha256(manifest).hexdigest() == "8c71b4fdb79071ad58f500dcd5a1c74841126fa22cec70d8784eeb5d5f16e3c5"
for entry in manifest.decode().splitlines():
    if entry.strip():
        expected, name = entry.split()
        assert sha256((src / name).read_bytes()).hexdigest() == expected, name

sys.path.insert(0, str(src))
from build_reinhardt_dc import build_reinhardt_dc_dag
from cdag_vm import (CompiledTM, DAGBuilder, build_canonical_frame, detect_vm_core,
                     parse_tbl_file, parse_tnf_file, table_to_tnf_line, verify_decoder_windows)

meta = json.loads((src / "nodc/reinhardt_nodc_meta.json").read_bytes())
assert meta["dc_mode"] == "none" and meta["trial"] == 61
old, _ = build_reinhardt_dc_dag(**{k:meta[k] for k in ("dc_mode", "g_order", "combine_p", "use_a34j_1")}, seed=61)
original = parse_tbl_file(str(src / "nodc" / meta["tbl_file"]))
assert original == parse_tnf_file(str(src / "nodc" / meta["tm_file"]))
assert len(original) == 287
perm = meta["phys_reg"]
assert perm == [6,2,0,4,5,7,8,1,3]

# Original DAG labels are below 300. The layout gives each new pair
# the successive labels 300,301,... and uses two replacement roots.
spec = (here / "layout.json").read_bytes()
assert sha256(spec).hexdigest() == "1365a9e5132f34ee994105185687447350c754d718c6e489df07214c691b5481"
plan = json.loads(spec)
builder = DAGBuilder(9)
@lru_cache(None)
def copy_original(i):
    node = old.nodes[i]
    if node.is_leaf:
        return builder.leaf(node.leaf)
    return builder.node(copy_original(node.left), copy_original(node.right))

edges = {300+i:pair for i,pair in enumerate(plan["pairs"])}
roots = dict(zip((228,271),plan["roots"]))
@lru_cache(None)
def subtree(i):
    if i < 300:
        return copy_original(i)
    left,right = edges[i]
    assert left<i and right<i
    return builder.node(subtree(left),subtree(right))

@lru_cache(None)
def replace(i):
    if i in roots:
        return subtree(roots[i])
    node = old.nodes[i]
    if node.is_leaf:
        return builder.leaf(node.leaf)
    return builder.node(replace(node.left),replace(node.right))


new = builder.build(replace(old.root_id)).compact()
assert (len(old.internal_node_ids()), old.max_depth()) == (251,40)
assert (len(new.internal_node_ids()), new.max_depth()) == (249, 30)
assert old.size == new.size == 6228
assert [op for _,op in old.sites()] == [op for _,op in new.sites()]
for inline in (False,True):
    for reg_order in (None,perm):
        assert old.to_rm_prog(reg_order,inline_clr=inline) == new.to_rm_prog(reg_order,inline_clr=inline)
print("Register program matches, changed addresses", sum(a!=b for a,b in zip(old.sites(),new.sites())))

# Physical references into the original decoder, with direct leaf arms
# for increment 1 and increment 5. The pinned all-site checks below cover
# the context-dependent shared subtrees.
location = {int(i):q for i,q in plan["reuse"].items()}
def arm(i,bit):
    if i == 52:
        return (0,-1,10) if bit else (1,1,79)
    if i == 237:
        assert bit==1
        return (0,-1,15)
    return bit,-1,location[i]

work = list(original)
for i,(left,right) in edges.items():
    location[i] = len(work)
    work.append([arm(right,0),arm(left,1)])
for q,root in zip((234,274),plan["roots"]):
    work[q] = [arm(root,0),work[q][1]]
pending = [0]
reachable = {0}
for q in pending:
    for tr in work[q]:
        if tr and tr[2] not in reachable:
            reachable.add(tr[2])
            pending.append(tr[2])
order = sorted(reachable)
index = {q:i for i,q in enumerate(order)}
table = [[(tr[0],tr[1],index[tr[2]]) if tr else None for tr in work[q]] for q in order]

assert len(table) == 285

def encode(tr):
    if tr is None:
        return "---"
    w,delta,q = tr
    return str(w) + ("R" if delta==1 else "L") + str(q)
tbl = "".join(" ".join(map(encode,row))+"\n" for row in table).encode()
tnf = (table_to_tnf_line(table)+"\n").encode()
for name, content in (("machine.tbl",tbl),("machine.tm",tnf)):
    print(name, sha256(content).hexdigest())
    if opt.emit:
        with (opt.emit / name).open("xb") as f:
            f.write(content)
    assert (here / name).read_bytes() == content
assert parse_tbl_file(str(here/"machine.tbl")) == parse_tnf_file(str(here/"machine.tm")) == table

def boot(tt,dag):
    """Literal simulation from a blank tape up to the first clean command."""
    ones = set()
    q = h = 0
    goals = {7263:(12,40,[0,2,3,0,0,0,0,6,0]), 71879:(21,181,[2]+[0]*8)}
    for steps in range(71880):
        if steps in goals:
            site, width, registers = goals[steps]
            phys = [None]*9
            for i,target in enumerate(perm):
                phys[target] = registers[i]
            assert (q,h)==(36,-3)
            assert ones == build_canonical_frame(dag.sites()[site][0],phys,width,h)
            print(len(tt),"blank boot",steps,"site",site,"width",width)
            if steps == 71879:
                return q,h,ones
        w,delta,q = tt[q][int(h in ones)]
        (ones.add if w else ones.discard)(h)
        h += delta
    raise AssertionError("Missed clean command")

def audit(tt, dag):
    assert [(q,b) for q,row in enumerate(tt) for b,t in enumerate(row) if t is None] == [(44,0)]
    assert all(t is None or (t[0] in (0,1) and t[1] in (-1,1) and 0<=t[2]<len(tt))
               for row in tt for t in row)
    pending = [0]
    reachable = {0}
    for q in pending:
        for t in tt[q]:
            if t and t[2] not in reachable:
                pending.append(t[2])
                reachable.add(t[2])
    assert reachable == set(range(len(tt)))
    assert dag.check_home_guard_invariant()[0]
    core = detect_vm_core(tt,9)
    assert core.root == 36 and core.copy0 == (284 if tt is original else index[284])
    assert [core.selector_inc(i) for i in range(9)] == list(range(8,17))
    assert [core.selector_dec(i) for i in range(9)] == list(range(18,27))
    for width in sorted({dag.max_depth(),40,181}):
        result = verify_decoder_windows(CompiledTM(tt,core,dag,perm,width,0),fuel=6*width+500)
        assert result.ok and result.num_sites==6228, result.errors[:5]
        print(len(tt),"width",width,"sites",result.num_sites,"max legs",result.max_fwd_steps,result.max_ret_steps)
    return boot(tt,dag)

assert audit(original,old) == audit(table,new)

def transcript(tt,dag):
    """Independent physical transcript, including actual clear-loop bypasses."""
    width = 64
    guard = bytes([0,1,1,1,1,1,1,0])
    frames = [bytes([1])*(width+1-len(path)) + bytes(int(c=="0") for c in reversed(path)) + guard
              for path,_ in dag.sites()]
    lookup = {frame:i for i,frame in enumerate(frames)}
    assert len(lookup)==6228
    def run(q,h,frame):
        bits = bytearray(frame)
        for step in range(600):
            assert 0<h<len(bits)
            tr = tt[q][bits[h]]
            if tr is None:
                return ("halt",)
            w,delta,q = tr
            bits[h] = w
            h += delta
            if (q,h)==(36,width):
                return ("site",lookup[bytes(bits)])
            if h==0:
                assert 8<=q<=26 and q!=17 and bits[0]==bits[1]==1
                assert tt[q][1]==(1,-1,q)
                return ("selector",q,bytes(bits))
        raise AssertionError("Window leg exceeded bound")
    events = []
    for frame in frames:
        assert frame[0]==frame[1]==1
        event = run(36,width,frame)
        if event[0]=="selector":
            _,q,after = event
            targets = []
            for ret in ((27,28) if q>=18 else (27,)):
                assert tt[ret][1]==(1,1,ret)
                target = run(ret,1,after)
                assert target[0]=="site"
                targets.append(target[1])
            event = (event[0],q,*targets)
        events.append(event)
    return events

trace = transcript(original,old)
assert trace == transcript(table,new)
print("Physical transcripts match",dict(Counter(x[0] for x in trace)))
print("PASS")

