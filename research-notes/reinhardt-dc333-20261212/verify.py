"""A machine-to-machine transfer certificate. Run with Python 3.10+ and assertions enabled.
Pass the original reinhardt-287-336-milestones directory at upstream 105a508ab.
No checkout writes. Source and upstream documentation credited in PROOF.md.
"""
from pathlib import Path
import hashlib, json, sys
from functools import lru_cache

assert __debug__
out=Path(__file__).resolve().parent
src=Path(sys.argv[1]).resolve()
digest=lambda b: hashlib.sha256(b).hexdigest()
manifest=(src/'SHA256SUMS').read_bytes()
assert digest(manifest)=='8c71b4fdb79071ad58f500dcd5a1c74841126fa22cec70d8784eeb5d5f16e3c5'
for entry in manifest.decode().splitlines():
    if entry.strip():
        h,p=entry.split()
        assert digest((src/p).read_bytes())==h, p
sys.path.insert(0,str(src))
from build_reinhardt_dc import build_reinhardt_dc_dag
from cdag_vm import CompiledTM, detect_vm_core, parse_tbl_file, parse_tnf_file, verify_decoder_windows
from cdag_vm.ir import DAGBuilder
from cdag_vm.verifier import build_canonical_frame

m=json.loads((src/'dc/reinhardt_dc_meta.json').read_text())
g,_=build_reinhardt_dc_dag(**{k:m[k] for k in ('dc_mode','g_order','combine_p','use_a34j_1')},seed=m['trial'])
old=parse_tbl_file(str(src/'dc'/m['tbl_file']))
changes={95:(93,173),117:(85,71),118:(76,117),121:(88,122),122:(120,71),134:(95,133),187:(71,122),200:(187,198),145:(95,76),141:(140,145),146:(141,144),188:(163,145),198:(188,196),263:(97,78),264:(91,263),287:(264,272)}
b=DAGBuilder(9)
@lru_cache(None)
def rewrite(i):
    n=g.nodes[i]
    if n.is_leaf:return b.leaf(n.leaf)
    x,y=changes.get(i,(n.left,n.right))
    return b.node(rewrite(x),rewrite(y))

d=b.build(rewrite(g.root_id)).compact()
assert d.size==g.size==8362
assert d.max_depth()==38 and g.max_depth()==40
assert len(g.internal_node_ids())==301 and len(d.internal_node_ids())==298
for inline in (False,True):
    assert g.to_rm_prog(inline_clr=inline)==d.to_rm_prog(inline_clr=inline)
    assert g.to_rm_prog(m['phys_reg'],inline_clr=inline)==d.to_rm_prog(m['phys_reg'],inline_clr=inline)
assert [a for _,a in g.sites()]==[a for _,a in d.sites()]

def boot(tt,dag):
    cells=set()
    state=head=0
    goals={7263:(12,40,m['boot_init_logical_regs']),71879:(21,181,[2]+[0]*8)}
    sites=dag.sites()
    for tick in range(71880):
        if tick in goals:
            pc,W,regs=goals[tick]
            phys=[None]*9
            for i,p in enumerate(m['phys_reg']):phys[p]=regs[i]
            assert (state,head)==(36,-3)
            assert cells==build_canonical_frame(sites[pc][0],phys,W,head)
            if tick==71879:return
        w,move,state=tt[state][int(head in cells)]
        (cells.add if w else cells.discard)(head)
        head+=move

def audit(tt,dag,n):
    assert len(tt)==n
    assert dag.check_home_guard_invariant()[0]
    reachable={0}
    for _ in range(n):
        reachable|={t[2] for i in reachable for t in tt[i] if t}
    assert reachable==set(range(n))
    assert [(i,j) for i,row in enumerate(tt) for j,t in enumerate(row) if t is None]==[(44,0)]
    core=detect_vm_core(tt,9)
    assert core.root==36
    boot(tt,dag)
    for W in sorted({dag.max_depth(),40,181}):
        r=verify_decoder_windows(CompiledTM(tt,core,dag,m['phys_reg'],W,0),fuel=6*W+500)
        assert r.ok,r.errors[:3]
        print(n,'W',W,'sites',r.num_sites,'max legs',r.max_fwd_steps,r.max_ret_steps,'OK')
audit(old,g,336)

raw=(out/'machine.tbl').read_bytes()
assert digest(raw)=='04fae3c084d90ef206e4494d1dd5be216aa90bf5fefd596d17ff593475420f44'
tt=parse_tbl_file(str(out/'machine.tbl'))
assert tt==parse_tnf_file(str(out/'machine.tm'))
audit(tt,d,333)
print('PASS',digest(raw))

# Rebuild by retaining unchanged decoder subtrees, then renumber the reachable part.
def relabel(tt):
    reach=[0];idx={0:0}
    for i in reach:
        for z in tt[i]:
            if z is not None and z[2] not in idx:idx[z[2]]=len(idx);reach.append(z[2])
    return reach
def keys(g):
    from functools import lru_cache
    @lru_cache(None)
    def f(i):
        n=g.nodes[i]
        if n.is_leaf:return n.leaf
        return (f(n.left),f(n.right))
    return f
base=keys(g)
addr={};bad=[];leaves={}
def visit(i,j):
    if base(i)in addr:
        if addr[base(i)]!=j:bad.append(('dup',i,j))
        return
    addr[base(i)]=j
    n=g.nodes[i]
    for b,y in enumerate((n.right,n.left)):
        if g.nodes[y].is_leaf:leaves[(base(y),b)]=old[j][b]
        else:
            tr=old[j][b]
            if tr is None or tr[:2]!=(b,-1):bad.append(('skip',i,j,b,tr));continue
            visit(y,tr[2])
visit(g.root_id,36)
def build(d):
    p=keys(d)
    w={i:r.copy() for i,r in enumerate(old)}
    from functools import lru_cache
    @lru_cache(None)
    def mapnode(i):
        key=p(i);n=d.nodes[i]
        if key in addr:return addr[key]
        if n.is_leaf:raise KeyError(n.leaf)
        row=[leaves[p(y),b] if d.nodes[y].is_leaf else (b,-1,mapnode(y)) for b,y in enumerate((n.right,n.left))]
        k=len(w);w[k]=row
        return k
    w[36]=w[mapnode(d.root_id)]
    return w,relabel(w)

u,reachable=build(d)
order=sorted(reachable)
idx={q:i for i,q in enumerate(order)}
assert tt==[[(x[0],x[1],idx[x[2]]) if x else None for x in u[q]] for q in order]

# Independent check of the physical instruction taken, including possible bypasses.
from cdag_vm.verifier import make_window

def transcript(tt,dag):
    W=64
    frames=[bytes(make_window(path,W+1)) for path,_ in dag.sites()]
    lookup={frame:i for i,frame in enumerate(frames)}
    assert len(frames)==len(lookup)==8362
    def leg(q,h,cells):
        bits=bytearray(cells)
        for k in range(600):
            assert 0<h<len(bits)
            t=tt[q][bits[h]]
            if t is None:return ('halt',)
            w,delta,q=t
            bits[h]=w
            h+=delta
            if (q,h)==(36,W):return ('site',lookup[bytes(bits)])
            if h==0:
                assert 8<=q<=26 and q!=17 and bits[0]==bits[1]==1
                assert tt[q][1]==(1,-1,q)
                return ('selector',q,bytes(bits))
        raise AssertionError('uncertified window leg')
    result=[]
    for frame in frames:
        assert frame[0]==frame[1]==1
        event=leg(36,W,frame)
        if event[0]=='selector':
            _,q,cells=event
            targets=[]
            for ret in ([27,28] if q>=18 else [27]):
                assert tt[ret][1]==(1,1,ret)
                out=leg(ret,1,cells)
                assert out[0]=='site'
                targets.append(out[1])
            result.append(('selector',q,*targets))
        else:result.append(event)
    return result

a=transcript(old,g)
b=transcript(tt,d)
assert a==b
from collections import Counter
print('Identical physical instruction transcripts',Counter(x[0] for x in a))
