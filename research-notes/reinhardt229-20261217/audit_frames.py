"""Independent full-frame tests of the 229-state Reinhardt table. Python >= 3.10.

Usage: python -B audit_frames.py PATH_TO_REINHARDT_287_336_MILESTONES PATH_TO_CANDIDATE
Uses the pinned upstream tree builder for expected address labels and the
instruction semantics. The parser, simulation, frame writer, and comparisons
do not call the optimizer, its checker or the upstream decoder simulator.
This finite audit supplements the arbitrary-width argument in the paper.
"""
from pathlib import Path
import sys, json, re
from hashlib import sha256
from functools import lru_cache
from collections import Counter

if not __debug__:
    raise RuntimeError("Enable assertions.")
up = Path(sys.argv[1]).resolve()
folder = Path(sys.argv[2]).resolve()
manifest = (up/'SHA256SUMS').read_bytes()
assert sha256(manifest).hexdigest() == '8c71b4fdb79071ad58f500dcd5a1c74841126fa22cec70d8784eeb5d5f16e3c5'
for line in manifest.decode().splitlines():
    if not line.strip():
        continue
    digest, name = line.split()
    assert sha256((up/name).read_bytes()).hexdigest() == digest
sys.path.insert(0, str(up))
from build_reinhardt_dc import build_reinhardt_dc_dag
from cdag_vm.ir import DAGBuilder

m = json.loads((up/'nodc/reinhardt_nodc_meta.json').read_text())
assert not m['combine_p'] and not m['use_a34j_1'] and m['dc_mode']=='none'
perm = [6,2,0,4,5,7,8,1,3]
old, _ = build_reinhardt_dc_dag(dc_mode="none", seed=61, g_order=m['g_order'],
                                combine_p=False, use_a34j_1=False)
plan = json.loads((folder/'layout.json').read_bytes())
assert len(plan["roots"])==1
replacements={228:plan["roots"][0]}
builder = DAGBuilder(9)

@lru_cache(None)
def tree(i, substitute):
    if substitute and i==272:
        return tree(233,True)
    if substitute and i in replacements:
        return tree(replacements[i], False)
    if i >= 300:
        l, r = plan['pairs'][i-300]
        assert l<i and r<i and not substitute
    else:
        nd = old.nodes[i]
        if nd.is_leaf:
            return builder.leaf(nd.leaf)
        l, r = nd.left, nd.right
    return builder.node(tree(l,substitute), tree(r,substitute))

candidate = builder.build(tree(old.root_id, True))
alphabet = "ABCDEFGHIJKLMNOPQRSTUVWXYabcdefghijklmnopqrstuvwxyz"
def table(path, tnf):
    binary = path.read_bytes()
    print("table",len(binary.splitlines()),sha256(binary).hexdigest())
    out, words = [], []
    for line in binary.decode("ascii").splitlines():
        fields = line.split()
        assert len(fields)==2
        word = ''
        row = []
        for s in fields:
            if s=='---':
                # Old TNF writes 1 on the stopping step, candidate TNF writes 0.
                # In the partial tables both entries are undefined.
                word += '1RZ' if path.parent==up/'nodc' else '0RZ'
                row.append(None)
            else:
                w, d, j = re.fullmatch(r'([01])([LR])(\d+)',s).groups()
                n = int(j)
                word += w + d + (alphabet[n] if n<len(alphabet) else f'[{n}]')
                row.append((int(w), 1 if d=='R' else -1, n))
        out.append(row)
        words.append(word)
    assert '_'.join(words) == tnf.read_text().strip()
    assert [(q,b) for q,row in enumerate(out) for b,tr in enumerate(row) if tr is None]==[(44,0)]
    conn = {0}
    for _ in range(len(out)):
        nxt = conn | {tr[2] for q in conn for tr in out[q] if tr}
        if nxt==conn:
            break
        conn=nxt
    assert conn==set(range(len(out)))
    return out

def frame(path, width, registers, head=0):
    assert width>=len(path)
    # Positions decrease from the head to the left. There are two zeros
    # between the padded address and the first of nine unary blocks.
    bits = path.ljust(width,"0").translate(str.maketrans("01","10"))
    bits += '00' + ''.join('1'*(1+k)+'0' for k in registers)
    return {head-i for i,t in enumerate(bits) if t=='1'} | set(range(head+2,head+8))

def boot(tt, addresses):
    ones = set()
    q = x = 0
    offset,head=(3,-8) if len(tt)==229 else (0,-3)
    for i in range(1,71880+offset):
        w,s,q = tt[q][x in ones]
        if w:
            ones.add(x)
        else:
            ones.discard(x)
        x += s
        if i-offset in (7263,71879):
            assert (q,x)==(36,head)
            j, width, regs = (12,40,[3,6,2,0,0,0,0,0,0]) if i-offset==7263 else (21,181,[0]*6+[2,0,0])
            assert ones==frame(addresses[j],width,regs,x),(i,j)
    return {u-head for u in ones}

def trial(tt, dag):
    addr = [s for s,_ in dag.sites()]
    prog = dag.to_rm_prog(perm, inline_clr=True)
    assert len(set(addr))==len(addr)==len(prog)
    end = boot(tt,addr)
    print("blank checkpoints OK", (7266,71882) if len(tt)==229 else (7263,71879),"sites",len(addr))
    for width,mode in [(max(map(len,addr)),0),(40,1),(181,2),(257,3)]:
        count = Counter()
        raw, longest = 0,0
        for pc,ins in enumerate(prog):
            reg = ([0]*9 if mode==0 else [3,5,2,4,1,3,2,5,7] if mode==1
                   else [(pc+5*r)%7 for r in range(9)] if mode==2 else [(11*pc+7*r)%31 for r in range(9)])
            ones = frame(addr[pc],width,reg)
            q,x = 36,0
            for step in range(1,10000):
                tr = tt[q][x in ones]
                if tr is None:
                    assert ins.kind=='HALT' and (q,x in ones)==(44,False)
                    break
                w,d,q = tr
                if w:
                    ones.add(x)
                else:
                    ones.discard(x)
                x += d
                if x==0 and q==36:
                    break
            else:
                raise AssertionError((pc,width,"no return"))
            raw += step
            longest = max(longest,step)
            if ins.kind=='HALT':
                assert tr is None
                count['halt']+=1
                continue
            assert tr and (q,x)==(36,0)
            k = width
            j = ins.nxt
            if ins.kind=='INC':
                reg[ins.reg]+=1
                k+=1
                count['inc']+=1
            elif ins.kind=='DEC':
                if reg[ins.reg]:
                    reg[ins.reg]-=1
                    k+=1
                    count['positive']+=1
                else:
                    j=ins.zero
                    count['zero']+=1
            else:
                assert ins.kind=='JMP'
                count['jump']+=1
            assert 0<=j<len(addr)
            expected = frame(addr[j],k,reg)
            assert ones==expected,(pc,width,ins,sorted(ones^expected))
        print("width",width,dict(sorted(count.items())),"total",raw,"max",longest)
    return end

base = table(up/'nodc'/m['tbl_file'], up/'nodc'/m['tm_file'])
test = table(folder/'machine.tbl',folder/'machine.tm')
assert len(test)==229 and sha256((folder/"machine.tbl").read_bytes()).hexdigest()=="d16cf84ac81efef5d87dd8169f9d4b8e8df630b18b6b7d9a6b96200fb993ae8a"
assert trial(base,old)==trial(test,candidate)
print("PASS. Each address tested with zero, positive and mixed registers. Full tape agreement.")
