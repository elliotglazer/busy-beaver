"""Local-window reachability followed by compatible Mealy-state quotienting."""
from pathlib import Path
from collections import deque
import json, hashlib, random

HERE = Path(__file__).resolve().parent
BASE = HERE.parent / "z1618-20261127" / "z1618.tm"

def read_table():
    rules = {}
    for line in BASE.read_text().splitlines():
        fields = line.split()
        if len(fields) != 5 or not fields[0].isdigit():
            continue
        q, a, b, d, p = fields
        rules[int(q), int(a)] = (int(b), d, int(p) if p.isdigit() and int(p)<1618 else -1)
    return [[rules[q,b] for b in range(2)] for q in range(len(rules)//2)]

def window_masks(table, radius):
    # Bit 0 is the leftmost cell, and bit radius is under the head.
    width = 2*radius+1
    high = 1 << (width-1)
    mid = 1 << radius
    windows = [bytearray(1 << width) for _ in table]
    queue = deque([(0,0)])
    windows[0][0] = 1
    masks = [0]*len(table)
    while queue:
        q,w = queue.popleft()
        b = int(bool(w & mid))
        masks[q] |= 1 << b
        v,d,p = table[q][b]
        if p < 0:
            continue
        written = w | mid if v else w & ~mid
        if d == 'R':
            choices = (written >> 1, (written >> 1) | high)
        else:
            shifted = (written << 1) & (2*high-1)
            choices = (shifted, shifted | 1)
        for x in choices:
            if not windows[p][x]:
                windows[p][x] = 1
                queue.append((p,x))
    return masks

def quotient(table,masks,seed):
    # Missing observations are don't-cares. Each successful trial satisfies
    # a local one-step simulation, checked independently after materialization.
    n=len(table)
    representatives=list(range(n))
    rows=[[row if masks[q] & (1<<b) else None for b,row in enumerate(t)] for q,t in enumerate(table)]
    def root(q):
        while q>=0 and q!=representatives[q]:
            q=representatives[q]
        return q
    def attempt(a,b):
        undo=[]
        work=[(a,b)]
        while work:
            a,b=map(root,work.pop())
            if a==b: continue
            if min(a,b)<0: break
            x,y=rows[a],rows[b]
            if any(i and j and i[:2]!=j[:2] for i,j in zip(x,y)): break
            undo.append((a,b,x))
            representatives[b]=a
            rows[a]=[i or j for i,j in zip(x,y)]
            work.extend((i[2],j[2]) for i,j in zip(x,y) if i and j)
        else: return True
        for a,b,x in reversed(undo):
            representatives[b]=b
            rows[a]=x
        return False
    order=[q for q in range(n) if masks[q]]
    rng=random.Random(seed)
    rng.shuffle(order)
    # A single-row class needs a covering partner. Fully defined bisimilar
    # states can be merged by the same procedure.
    for i,q in enumerate(order):
        if root(q)!=q: continue
        for p in order[:i]:
            if root(p)!=p or p==q: continue
            if attempt(p,q): break
    classes=sorted({root(q) for q in order},key=lambda q:(q!=root(0),q))
    ids={q:i for i,q in enumerate(classes)}
    mapping=[ids[root(q)] if masks[q] else None for q in range(n)]
    def renamed(row):
        if row is None: return (0,'R',0)
        w,d,p=row
        return w,d,ids[root(p)] if p>=0 else -1
    out=[[renamed(row) for row in rows[q]] for q in classes]
    for q,flags in enumerate(masks):
        for b in (0,1):
            if flags & (1<<b):
                w,d,p=table[q][b]
                assert out[mapping[q]][b]==(w,d,mapping[p] if p>=0 else -1)
    return out,mapping

if __name__=='__main__':
    t=read_table()
    assert len(t)==1618
    baseline_map=json.loads((BASE.parent/'map.json').read_text())['map']
    raw_mask=(BASE.parent/'independent-mask.bin').read_bytes()
    masks=[0]*len(t)
    for i,allowed in enumerate(raw_mask):
        if allowed:
            masks[baseline_map[i//2]] |= 1 << (i%2)
    local=window_masks(t,4)
    masks=[a & b for a,b in zip(masks,local)]
    best=len(t)+1
    sizes=[]
    for seed in range(5):
        out,mapping=quotient(t,masks,seed)
        sizes.append(len(out))
        if len(out)<best:
            best=len(out)
            payload=''.join(f"{q} {b} {w} {d} {p if p>=0 else best}\n" for q,row in enumerate(out) for b,(w,d,p) in enumerate(row))
            (HERE/'candidate.tm').write_bytes(payload.encode())
            (HERE/'quotient.json').write_text(json.dumps(dict(radius=4,seed=seed,mapping=mapping,masks=masks)))
    print(json.dumps(dict(baseline=len(t),reachableRows=sum(x.bit_count() for x in masks),sizes=sizes,sha256=hashlib.sha256((HERE/'candidate.tm').read_bytes()).hexdigest())))
