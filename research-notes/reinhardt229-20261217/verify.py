"""Rebuild and check this ZFR machine. See README.md for the proof and provenance.
Use Python 3.10+ with assertions, and the pinned maxilism R287 directory.
Tests need no SAT solver or network access. Do not use -O.
"""
# Adapted from the R273 checker and maxilism's R287 construction (CC BY 4.0).
# This file checks concrete artifacts. It does not prove the metamathematics.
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
parser.add_argument("--skip-probes", action="store_true", help="omit the optional symbolic Hilbert controls")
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
spec = (here / "layout.json").read_bytes()
assert sha256(spec).hexdigest() == "868756e40082b8ddc177dc303664c8a701075dfb7d72c995a69e5a1092129059"
plan = json.loads(spec)
if opt.emit:
    opt.emit.mkdir(exist_ok=False, parents=True)

def encode(tr):
    if tr is None:
        return "---"
    w,delta,q = tr
    return str(w) + ("R" if delta==1 else "L") + str(q)
def as_bytes(tt):
    return "".join(" ".join(map(encode,row))+"\n" for row in tt).encode()

# Regenerate a three-command DAG. 228 is the formula replacement and 272
# is the tag branch which formerly admitted the special ELEM command.
def dispatch(old, original, plan):
    from cdag_vm import DAGBuilder
    assert len(plan['roots'])==1 and plan['roots'][0]==299+len(plan['pairs'])
    builder=DAGBuilder(9)
    edges={300+i:pair for i,pair in enumerate(plan['pairs'])}
    roots=dict(zip((228,271),plan['roots']))
    location={int(i):q for i,q in plan['reuse'].items()}
    @lru_cache(None)
    def copy(i):
        node=old.nodes[i]
        if node.is_leaf:return builder.leaf(node.leaf)
        return builder.node(copy(node.left),copy(node.right))
    @lru_cache(None)
    def subtree(i):
        if i<300:return copy(i)
        l,r=edges[i]
        assert l<i and r<i
        return builder.node(subtree(l),subtree(r))
    @lru_cache(None)
    def replace(i):
        if i==272:return replace(233)
        if i in roots:return subtree(roots[i])
        node=old.nodes[i]
        if node.is_leaf:return builder.leaf(node.leaf)
        return builder.node(replace(node.left),replace(node.right))
    new=builder.build(replace(old.root_id)).compact()
    work=list(original)
    def arm(i,b):
        if i==52:return (0,-1,10) if b else (1,1,79)
        if i==237:
            assert b==1
            return (0,-1,15)
        return (b,-1,location[i])
    for i,(left,right) in edges.items():
        location[i]=len(work)
        work.append([arm(right,0),arm(left,1)])
    for q,root in zip((234,274),plan['roots']):
        work[q]=[arm(root,0),work[q][1]]
    work[275]=[work[275][0],(1,-1,238)]
    assert plan["foldMode"] in ("native","bypass85")
    if plan["foldMode"]=="bypass85":
        assert work[85]==[(0,1,252),(1,-1,84)]
        work[85]=[(1,1,79),work[85][1]]
    pending=[0]
    reachable={0}
    for q in pending:
        for tr in work[q]:
            if tr and tr[2] not in reachable:
                reachable.add(tr[2]);pending.append(tr[2])
    index={q:i for i,q in enumerate(sorted(reachable))}
    tt=[[(tr[0],tr[1],index[tr[2]]) if tr else None for tr in work[q]] for q in sorted(reachable)]
    return new,tt,index


"""Deterministic reassembly of parent-sensitive decoder state folds."""
def fold(table, folds, index=None):
    # Input state numbers refer to the compact pre-fold table.
    redirects = {}
    work = [list(row) for row in table]
    reserved = set()
    done = set()
    for a,b,routes in folds:
        assert 45 <= a < len(table) and 45 <= b < len(table)
        assert len({a,b}) == 2 and {a,b}.isdisjoint(done)
        done.update((a,b))
        assert len(routes) == 2
        for side,q in enumerate((a,b)):
            inbound = {(d,tr[:2]) for row in table for d,tr in enumerate(row) if tr and tr[2]==q}
            assert inbound == {(side,(side,-1))}, (q, inbound)
        for d,h in enumerate(routes):
            if h is None:
                assert table[a][d] == table[b][d]
                continue
            assert 0<=h<len(table)
            reserved.add(h)
            for side,q in enumerate((a,b)):
                w,step,c=table[h][side]
                assert (w,step)==(side,-1)
                assert table[c][d]==table[q][d]
                reserved.add(c)
            work[a][d]=(d,1,h)
        redirects[b]=a
    assert reserved.isdisjoint(done)
    compact={q:i for i,q in enumerate(q for q in range(len(work)) if q not in redirects)}
    lookup={q:compact[redirects.get(q,q)] for q in range(len(work))}
    if index is not None:
        for q,v in list(index.items()):index[q]=lookup[v]
    def tr(t):
        if t:return (t[0],t[1],lookup[t[2]])
    return [[tr(t) for t in work[q]] for q in compact]

def boot_squeeze(tt, proof):
    # Discard the other two startup-only states and choose a fresh exit
    # into the existing decoder. All post-guard transitions are immutable.
    a=0
    b,r=[t[2] for t in tt[0]]
    k=tt[b][0][2]
    assert tt[0]==[(1,1,b),(1,-1,r)]
    assert tt[b]==[(0,1,k),(1,1,b)]
    assert tt[k]==[(1,-1,k),(1,-1,0)]
    assert len({0,b,k,r})==4
    assert proof['template'] in (0,1)
    assert proof['deleted']==sorted([b,k]) and proof['old_boot']==[0,b,k]
    assert sha256(as_bytes(tt)).hexdigest()==proof['source_sha256']
    drop={b,k}
    active=[q for q in range(len(tt)) if q not in drop]
    pos={q:i for i,q in enumerate(active)}
    x=proof['old_exit_target']
    assert x in pos and x!=0
    def image(t):
        if t is None:return None
        w,d,j=t
        assert j!=0
        return w,d,pos[j]
    out=[[(1,2*proof['template']-1,pos[x]),(1,-1,pos[r])]]
    out.extend([image(t) for t in tt[q]] for q in active[1:])
    assert len(out)==proof['states'] and sha256(as_bytes(out)).hexdigest()==proof['table_sha256']
    # Replay the *entire* guard after launch. Track every nonblank cell.
    def goal(t,steps):
        head=q=0
        ones=set()
        for _ in range(steps):
            w,d,q=t[q][int(head in ones)]
            (ones.add if w else ones.discard)(head)
            head+=d
        return q,head,{i-head for i in ones}
    assert proof["old_guard_step"]==16 and 0<proof["new_guard_step"]<96
    assert goal(tt,16)==(r,-2,set(range(1,7)))
    assert goal(out,proof['new_guard_step'])==(pos[r],-2+proof['translation'],set(range(1,7)))
    assert (r,pos[r])==(proof['old_guard_state'],proof['new_guard_state'])
    print("Guard coincides up to translation",proof['translation'],"at step",proof['new_guard_step'])
    return out,pos

new,unfolded,index=dispatch(old,original,plan)
packed=fold(unfolded,plan["folds"],index)
table,index2=boot_squeeze(packed,plan['boot'])
print("Counts:",len(original),len(unfolded),len(packed),len(table))
assert (len(unfolded),len(packed),len(plan['pairs']),len(plan['folds']))==(240,231,125,9)
assert sha256(as_bytes(table)).hexdigest()=="d16cf84ac81efef5d87dd8169f9d4b8e8df630b18b6b7d9a6b96200fb993ae8a"
assert new.size==4823 and new.max_depth()==32
print("Logical DAG:",len(new.internal_node_ids()),"internal nodes")
assert len(table)==229 and 1<=new.max_depth()<=40
assert (here/'preboot.tbl').read_bytes()==as_bytes(packed)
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
    assert core.root == 36 and core.copy0 == (284 if tt is original else index2[index[284]])
    assert [core.selector_inc(i) for i in range(9)] == list(range(8,17))
    assert [core.selector_dec(i) for i in range(9)] == list(range(18,27))
    for width in sorted({dag.max_depth(),40,181}):
        result = verify_decoder_windows(CompiledTM(tt,core,dag,perm,width,0),fuel=6*width+500)
        assert result.ok and result.num_sites==dag.size, result.errors[:5]
        print(len(tt),"width",width,"sites",result.num_sites,"max legs",result.max_fwd_steps,result.max_ret_steps)

audit(original,old)
audit(table,new)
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


import calculus_rdc_v8 as c
from calculus_rdc_v8 import sI as I, sE as E, sQ as Q, sJ as J, sM as M, sNeg as N, sInt as C, sP as P

A,D,H,U,T=map(c.sVar,("a","d","h","u","t"))
def bytecode(x):
    if x.kind=="ADD1":return bytecode(x.a)+["inc1"]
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

def fixed():
    # Literal F238 expressions. J(output,input) is stored in that order.
    a,d,h=map(c.sVar,'adh')
    i,j,k,l=map(C,range(4))
    member=M(d,h)
    denial=Q(l,Q(j,I(J(l,j),M(l,j))))
    image=Q(j,I(N(E(l,j)),Q(i,I(N(E(k,i)),d))))
    trans=I(P(d,C(2)),I(d,I(J(k,i),I(J(l,j),image))))
    f=c.sG_map(a,d,h)['found']
    return {
        'bind':I(P(h,c.sAdd1(a)),I(P(d,c.sAdd1(a)),P(Q(a,I(d,h)),a))),
        'vmj':I(J(d,h),Q(a,J(d,h))),
        'a34q':I(I(Q(a,I(M(a,h),M(a,d))),N(Q(a,I(M(h,a),M(d,a))))),E(d,h)),
        'vmq':I(member,Q(a,member)),
        'jtot':N(Q(a,I(J(a,h),denial))),
        'found':I(N(f.b),N(f.a)),
        'seed':P(member,member),
        'transfer':trans,
        'hull':N(c.sCoreQ(a,d,h)),
    }

def explicit(x):
    if x.kind=='VAR':
        return x.val
    if x.kind=='INT':
        return str(x.val)
    if x.kind=='ADD1':
        return explicit(x.a)+'+1'
    if x.kind=='I' and x.b==C(2):
        return 'N('+explicit(x.a)+')'
    return x.kind+'('+explicit(x.a)+','+explicit(x.b)+')'

def check_body(prog, start, end, expr):
    tokens=bytecode(expr)
    assert c.exec_tokens_sym(tokens,T,[],A,D,H,U)==(expr,[T],A,D,H)
    pos=start
    for code in tokens:
        mac=routines[code]
        for j,(op,r,x,y) in enumerate(mac):
            ex=(op,r,pos+x,pos+y if y!=-1 else -1)
            assert prog[pos+j]==ex,(pos,code,j,ex,prog[pos+j])
        pos+=len(mac)
    assert pos==end
    print("verified body",start,end,"tokens",len(tokens),"ops",end-start)

# Check both symbolic heads and every edge of the new formula block.
# All remaining edges are compared independently in controls3.
# Optional memory reduction for the supplied symbolic proof-printer tests.
# Existing objects remain pinned. Each new formula has the same intern key,
# and its cache entry survives at least as long as any reference to it.
from weakref import WeakValueDictionary
from collections import deque
class _WeakFormula(c.SCode):
    __slots__ = ("__weakref__",)
class _InternTable:
    def __init__(self, old):
        self.old = old
        self.weak = WeakValueDictionary()
        self.hot = deque(maxlen=32768)
    def get(self,key):
        x = self.old.get(key)
        return x if x is not None else self.weak.get(key)
    def __setitem__(self,key,value):
        self.weak[key] = value
        self.hot.append(value)
c.SCode = _WeakFormula
c._SCODE_CACHE = _InternTable(c._SCODE_CACHE)

import controls3 as probes
g=fixed()
spec=plan['spec']
assert [name for name,_,_ in spec]==list(g)
expr=probes.grouped(g,*probes.grouping(g,spec))
for name,x in g.items():
    print(name, explicit(x))
print("package", explicit(expr))
# Direct, separate spelling of the two negative groups in the paper.
def neg_chain(children, end):
    for child in reversed(children):
        end=I(child,end)
    return N(end)
block=neg_chain([g[k] for k in ('bind','vmj','a34q','vmq')],g['jtot'].a)
assert expr==neg_chain([block,g['found'],g['seed'],g['transfer']],c.sCoreQ(A,D,H))
import rmcheck
rmcheck.check(new_prog)
check_body(new_prog,966,len(new_prog)-110,expr)
check_body(old_prog,967,5449,c.sAxG_RDC(A,D,H,meta["g_order"]))
probes.commands3(table,new,old,perm,packed)
if not opt.skip_probes:
    probes.proof_words(g,shift=0,spec=spec)
print("PASS",len(table),"states",new.size,"sites",new.max_depth(),"depth",
      len(plan['folds']),"physical merges")
