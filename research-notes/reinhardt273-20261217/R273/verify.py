"""Regenerate the R273 no-DC Reinhardt table and verify the transfer from maxilism's 287.
Python 3.10+. Run with the path to the pinned reinhardt-287-336-milestones.
Pass --emit EMPTY-DIRECTORY to also save the two regenerated encodings.
"""
# Adapted from the December 12 R285 verifier and maxilism's CC BY 4.0
# R287 package. See PROOF.md for sources and changes.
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
assert sha256(spec).hexdigest() == "407849e1f168219f9b784ab9b60f5e3b7f18ed21e4aa512d64cc1185bf2a74fd"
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
assert (len(new.internal_node_ids()),new.max_depth(),new.size)==(237,30,5968)
assert old.size==6228
assert plan["roots"] == [396,414] and len(edges) == 115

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

assert len(table) == 273
assert sum(q < len(original) for q in reachable) == 158
assert sum(tr is not None for row in table for tr in row) == 545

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
assert (src/"nodc"/meta["tm_file"]).read_text().split("_")[44].startswith("1RZ")
assert tnf.split(b"_")[44].startswith(b"0RZ")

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
        assert result.ok and result.num_sites==dag.size, result.errors[:5]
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
    assert len(lookup)==dag.size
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

# Label the exact gates by their *semantic* expressions. This is independent
# of the optimizer's operation dictionary, choice indices and pairing plan.
import calculus_rdc_v8 as c
from calculus_rdc_v8 import sI as I, sE as E, sQ as Q, sJ as J, sM as M, sNeg as N, sInt as C, sP as P

original_gates = c.sG_map
def revised_gates(a,d,h):
    gm=original_gates(a,d,h)
    gm.pop("jfun")
    gm.pop("pimpall")
    gm["pall"]=original_gates(a,h,d)["pall"]
    gm["jtot"]=N(Q(h,N(J(a,h))))
    x=gm["ext"]
    gm["ext"]=I(x.b.a,I(x.a,x.b.b))
    x=gm["a34j"]
    # (X -> not Y) -> E becomes (Y -> not X) -> E.
    gm["a34j"]=I(I(x.a.b.a,N(x.a.a)),x.b)
    gm["pimp"]=I(P(d,C(0)),I(P(h,C(0)),P(I(h,d),C(0))))
    gm["jnontriv"]=N(Q(h,Q(a,I(N(J(a,h)),E(a,h)))))
    order="jtot pimp vmq found a34q ext pmem pall jnontriv a34j vmj"
    names=order.split()
    assert len(set(names))==len(names)==len(gm)==11 and set(gm)==set(names)
    return {name:gm[name] for name in names}

A,D,H,U,T=map(c.sVar,("a","d","h","u","t"))
def bundle(gates,a,d,h):
    body=c.sCoreQ(a,d,h)
    for gate in list(gates.values())[::-1]:
        body=I(gate,body)
    return N(body)

def bytecode(x):
    if x.kind=="VAR":
        return ["p"+x.val]
    if x.kind=="INT":
        return ["p0"]+["inc1"]*x.val
    l,r=(x.b,x.a) if x.kind=="Q" else (x.a,x.b)
    return bytecode(l)+bytecode(r)+["opI"]+["inc1"]*"IQMEJP".index(x.kind)

# These are the full local register routines, including every target. Local
# target n (one past a length n block) is the only permitted outgoing edge.
# The list is deliberately fixed instead of being inferred at run time.
def inc(r,j):return ("INC",r,j,-1)
def dec(r,j,k):return ("DEC",r,j,k)
push=[dec(2,1,2),inc(6,0),inc(1,3),dec(6,4,5),inc(7,2),dec(1,6,7),inc(6,5),dec(6,3,8),dec(7,9,10),inc(2,8)]
def push_from(r):
    return push+[dec(r,11,13),inc(1,12),inc(6,10),dec(6,14,15),inc(r,13)]
op=[dec(2,1,6),dec(6,2,3),inc(7,0),dec(7,4,5),inc(6,3),inc(6,0),
    dec(7,7,8),inc(2,6),inc(1,9),dec(6,10,11),inc(7,8),dec(1,12,13),
    inc(6,11),dec(6,9,14)]+[inc(1,i) for i in range(15,21)]+[dec(7,14,21)]
routines={"pa":push_from(3),"pd":push_from(4),"ph":push_from(5),
          "opI":op,"inc1":[inc(1,1)],"p0":push}

def register_trace(tt,dag):
    events=transcript(tt,dag)
    logical=[]
    for event in events:
        if event[0]=="selector":
            _,q,*dests=event
            if q>=18:
                assert len(dests)==2
                ins=dec(perm.index(q-18),*dests)
            else:
                assert 8<=q<=16 and len(dests)==1
                ins=inc(perm.index(q-8),*dests)
        elif event[0]=="site":
            ins=("JMP",-1,event[1],-1)
        else:
            assert event==("halt",)
            ins=("HALT",-1,-1,-1)
        logical.append(ins)
    for actual,ref in zip(logical,dag.to_rm_prog(inline_clr=True),strict=True):
        assert actual==(ref.kind,ref.reg,ref.nxt,ref.zero),(actual,ref)
    print(len(tt),"literal width 64",dict(Counter(x[0] for x in logical)))
    return logical
old_prog=register_trace(original,old)
new_prog=register_trace(table,new)

def zone(program,gates):
    formula=bundle(gates,A,D,H)
    code=bytecode(formula)
    assert c.exec_tokens_sym(code,T,[],A,D,H,U)==(formula,[T],A,D,H)
    first=967
    cur=first
    for name in code:
        macro=routines[name]
        for i,(op,r,to,zero) in enumerate(macro):
            expect=(op,r,cur+to,cur+zero if zero!=-1 else -1)
            assert program[cur+i]==expect,(cur,i,name,program[cur+i],expect)
        cur+=len(macro)
    assert len(program)-cur==779
    entries=[(i,target) for i,ins in enumerate(program) if not first<=i<cur
             for target in ins[2:] if first<=target<cur]
    assert entries==[(966,967)]
    print("main body",first,cur,"tokens",len(code),"sites",cur-first,"entry",entries)
    return first,cur
legacy={k:original_gates(A,D,H)[k] for k in meta["g_order"]}
assert bundle(legacy,A,D,H)==c.sAxG_RDC(A,D,H,meta["g_order"])
order=list(revised_gates(A,D,H))
lo,end_old=zone(old_prog,legacy)
lo2,end_new=zone(new_prog,revised_gates(A,D,H))
assert lo==lo2 and end_old-end_new==260
def shifted(i):
    assert not (lo<i<end_old)
    return i if i<=lo else i+end_new-end_old
def compare_exterior(prog1,prog2):
    for i,(op,r,n,z) in enumerate(prog1):
        if not lo<=i<end_old:
            assert prog2[shifted(i)]==(op,r,shifted(n),shifted(z)),i
compare_exterior(old_prog,new_prog)
for inline in (False,True):
    def model(dag):
        return [(x.kind,x.reg,x.nxt,x.zero) for x in dag.to_rm_prog(inline_clr=inline)]
    compare_exterior(model(old),model(new))
print("Unchanged outside main body",lo+779,"ordered instructions, including elementarity and dispatch")

# Positive controls start with a supplied frame. They are not blank-run halts.
def positive(cmd,logical,expected):
    from nodc.verify_reinhardt import cEncodeCmds4
    logical=logical+[cEncodeCmds4(cmd)]
    width=40
    pc=21
    def frame():
        regs=[0]*9
        for j,p in enumerate(perm):regs[p]=logical[j]
        return build_canonical_frame(new.sites()[pc][0],regs,width,0)
    ones=frame()
    q,h=36,0
    total=0
    for step in range(1,2001):
        op,r,n,z=new_prog[pc]
        for _ in range(15000):
            total+=1
            tr=table[q][int(h in ones)]
            if tr is None:
                assert op=="HALT" and pc==10 and step==expected
                print("positive control",cmd,"literal steps",total,"register steps",step)
                return
            w,delta,q=tr
            (ones.add if w else ones.discard)(h)
            h+=delta
            if (q,h)==(36,0):break
        else:raise AssertionError("instruction exceeded budget")
        if op=="INC":
            logical[r]+=1
            width+=1
        elif op=="DEC":
            if logical[r]:
                logical[r]-=1
                width+=1
            else:n=z
        else:assert op=="JMP"
        pc=n
        assert ones==frame(),(step,op,r,pc,width)
    raise AssertionError("missed supplied halt")
positive([(0,)],[2,1,0,0,0,0,0,0],20)
positive([(2,1),(0,)],[2,2,0,0,0,c.cI_int(2,1),0,0],654)

# Source-level checks exercise the exact Hilbert proof printer with this
# row's gates. Injected hypotheses are confined to a symbolic test object.
import hilbert_smoke_compiler as hp
def current_bundle(a,d,h,keys):
    g=revised_gates(a,d,h)
    assert list(g)==list(keys)
    return bundle(g,a,d,h)
hp.sAxG_RDC=current_bundle
hp.sG_map=revised_gates

def trial(proof,hyp):
    sim=hp.Enum4Machine(order,"none",injected=[hyp])
    hp.run_proof_on_machine(sim,proof)
    if not sim.halted:
        hp.run_word_PA(sim)
        sim.shift()
        sim.shift()
    assert sim.halted and sim.stats["inject"]==1
    print("symbolic refutation with test hypothesis",sim.stats)
    return sim.stats
def probe(proof):
    hyp=N(proof.goal)
    return trial(hp.p_MP(hp.p_ExFalso(C(1)),hp.p_MP(hp.p_INJ(hyp),proof)),hyp)

vx,vy,vz=map(C,(0,1,2))
def extract(key,a,d,h):
    p=hp.p_ExtractG(a,d,h,order,key)
    assert p.goal==revised_gates(a,d,h)[key]
    return p
for key in order:extract(key,vx,vy,vz)
pnt=extract("jnontriv",vx,vy,vz)
hyp=pnt.goal.a
assert pnt.goal==N(hyp)
trial(hp.p_MP(hp.p_ExFalso(C(1)),hp.p_MP(pnt,hp.p_INJ(hyp))),hyp)

# Derive Pure(theta) from the literal gates, then fire PElem2* at theta.
m12,m02=M(vy,vz),M(vx,vz)
theta=Q(vz,I(m12,m02))
assert c.eval_scode_int(theta,{})==957528259
pm12=extract("pmem",vx,vy,vz)
pm02=extract("pmem",vy,vx,vz)
pi=extract("pimp",vx,m02,m12)
pbody=hp.p_MP(hp.p_MP(pi,pm02),pm12)
pa=extract("pall",vx,vz,I(m12,m02))  # reversed h,d
ptheta=hp.p_MP(pa,pbody)
assert ptheta.goal==P(theta,vx)
fired=hp.p_MP(hp.p_PElem2(theta),ptheta)
assert fired.goal==c.sPElem2Star(theta).b
assert probe(fired)["elem_dc"]==1
print("Pure inclusion and PElem2* verified at",c.eval_scode_int(theta,{}))
print("PASS")


