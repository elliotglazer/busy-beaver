"""Price two push placements and an existing AX transfer donor on the return-deleted table."""
from pathlib import Path
from collections import Counter
import hashlib
import json

root = Path(__file__).resolve().parent
old = root.parent
base = {}
for line in (old / 'mp-fallthrough206.tm').read_text().splitlines():
    q,b,w,d,t = line.split()
    base[int(q),int(b)] = int(w), (1 if d=='R' else -1), int(t)
labels = json.loads((old/'mp-fallthrough206-receipt.json').read_text())['native_to_dense']
entry = labels['74']
source = json.loads((old/'mp-fallthrough206.sites.json').read_text())
original = json.loads((old/'zf-source-sites.json').read_text())
def prefix(i):
    return source[i][0]
def state_at(p):
    tape={-1:1, **{i:int(b) for i,b in enumerate(p)}}
    q,h=entry,0
    for step in range(1000):
        if h==len(p):
            return q
        w,d,q=base[q,tape[h]]
        tape[h]=w
        h+=d
    raise ValueError(p)
push = state_at(prefix(4302)[:-2])
donor_path=prefix(4206)[:-1]
donor = state_at(donor_path)
assert [r[1:] for r in source if r[0].startswith(donor_path)]==[['CD',4],['CI',5],['CC',2]]
assert [r[1:] for r in source if r[0].startswith(prefix(4302)[:-2])]==[r[1:] for r in original[4302:4321]]
def patch(T,p,row):
    initial=dict(T)
    def alloc(pair):
        for q,b in T.copy():
            if b==0 and (T[q,0],T[q,1])==pair:
                return q
        q=max([206]+[q for q,b in T])+1
        T[q,0],T[q,1]=pair
        return q
    for j in reversed(range(len(p))):
        q=state_at(p[:j])
        b=int(p[j])
        incoming=sum(t==q for _,_,t in T.values())
        if incoming==1 or j==0:
            T[q,b]=row
            return
        rows=[T[q,0],T[q,1]]
        rows[b]=row
        newq=alloc(tuple(rows))
        row=int(p[j-1]),1,newq
def run(protect_fail,keepzero):
    T=dict(base)
    def make(r0,r1):
        for q,b in T.copy():
            if b==0 and (T[q,0],T[q,1])==(r0,r1):
                return q
        q=max(206,max(q for q,b in T))+1
        T[q,0],T[q,1]=r0,r1
        return q
    ax=prefix(4221); fail=prefix(4301)
    for addr in ([ax,fail] if protect_fail else [ax]):
        q=state_at(addr[:-1]); assert addr[-1]=='1'
        returnrow=base[q,1]
        node=make((0,1,push),returnrow)
        patch(T,addr,(1,1,node))
    # Replace complete MP-success continuation by optional PushZero followed by D→H.
    addr=prefix(4302)[:-3]
    assert [r[1:] for r in source if r[0].startswith(addr)]==[r[1:] for r in original[4302:4328]]
    node=make((0,1,push),(1,1,donor)) if keepzero else donor
    patch(T,addr,(1,1,node))
    states=set(); todo=[0]
    while todo:
        q=todo.pop()
        if q==206 or q in states: continue
        states.add(q)
        todo.extend(T[q,b][2] for b in (0,1))
    names={q:i for i,q in enumerate(sorted(states))}; names[206]=len(states)
    literal=''.join(f'{names[q]} {b} {w} {"R" if d==1 else "L"} {names[t]}\n' for (q,b),(w,d,t) in sorted(T.items()) if q in states)
    f=root/f'split-{int(protect_fail)}-{int(keepzero)}.tm'; f.write_bytes(literal.encode())
    tape=set();q=h=0
    for n in range(120000):
        if q==206:break
        b=int(h in tape);w,d,q=T[q,b]
        if w:tape.add(h)
        else:tape.discard(h)
        h+=d
    return dict(decoder_entry=names[entry],failure_push=protect_fail,success_zero_push=keepzero,states=len(states),table=f.name,sha256=hashlib.sha256(f.read_bytes()).hexdigest(),blank_halt=n if q==206 else None,blank_step_limit=120000)
out=[run(f,z) for f in (False,True) for z in (False,True)]
(root/'split-prices.json').write_text(json.dumps(out,indent=2))
print(out)

