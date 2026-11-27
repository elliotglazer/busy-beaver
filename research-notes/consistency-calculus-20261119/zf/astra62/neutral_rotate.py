"""Enumerate single count-neutral closed source rotations that can affect blank boot."""
from pathlib import Path
from collections import Counter,defaultdict
import hashlib,json,sys,time
root=Path(__file__).resolve().parent
sys.path.insert(0,'C:/Users/glaze/Documents/Codex/2026-11-12/k215-optimization/lanes/emitter-sharing')
import source_language as s
stem='ax-implicit-mp'
meta=json.loads((root/(stem+'-receipt.json')).read_text())
rows=json.loads((root/(stem+'.sites.json')).read_text())
tree=s.tree(rows)
base={(int(q),int(b)):(int(w),1 if d=='R' else -1,int(t)) for q,b,w,d,t in (l.split() for l in (root/(stem+'.tm')).read_text().splitlines())}
entry=meta['decoder_entry'];exitq=meta['states']
groups=defaultdict(set);prefixes=defaultdict(list)
def visit(n,p,q):
    if s.leaf(n):return
    groups[q].add(n);prefixes[q].append(p)
    for b in (0,1):
        if s.leaf(n[b]):continue
        data={-1:1,**{i:int(x) for i,x in enumerate(p+str(b))}}
        tape=data.copy();z=q;h=len(p)
        for _ in range(100):
            if h==len(p)+1:break
            w,d,z=base[z,tape[h]];tape[h]=w;h+=d
        assert h==len(p)+1 and data==tape
        visit(n[b],p+str(b),z)
visit(tree,'',entry)
pure={q for q in groups if all(base[q,b][:2]==(b,1) for b in (0,1)) and len(groups[q])==1}
indeg=Counter(t for w,d,t in base.values())
bootns={'__file__':str(root/'implicit_boot.py')}
exec((root/'implicit_boot.py').read_text(encoding='utf-8-sig').split('limit=150000')[0],bootns)
def boot(T,bound):
    tape=set();q=h=0;reads=set();frame=bootns['frame'];blank=set()
    for tick in range(bound+1):
        if q==exitq:return 'halt',tick,None,reads
        if not tape:
            if q in blank:return 'cycle',tick,None,reads
            blank.add(q)
        if q==entry:
            f=frame(h,tape)
            if f:return 'scheduler',tick,f,reads
        b=int(h in tape);reads.add((q,b));w,d,q=T[q,b]
        if w:tape.add(h)
        else:tape.discard(h)
        h+=d
    return 'bounded',bound,None,reads
orig=boot(base,50000);assert orig[:2]==('halt',44441)
before=s.graph_intervals(rows)
candidates=[];successful=[];start=time.monotonic();eligible=0
for q in sorted(pure):
    for side in (0,1):
        r=base[q,side][2]
        if r not in pure or indeg[r]!=1 or r==q:continue
        old=next(iter(groups[q])); rn=next(iter(groups[r]));assert old[side]==rn
        A,B,C=(old[0],rn[0],rn[1]) if side else (rn[0],rn[1],old[1])
        if not all(s.boundary(v)==(0,0,False) for v in (A,B,C)):continue
        eligible+=1
        if not any(z in (q,r) for z,b in orig[3]):continue
        repl=((A,B),C) if side else (A,(B,C))
        t=tree
        for pref in sorted(prefixes[q],key=len,reverse=True):t=s.replace(t,pref,repl)
        nr=s.sites(t)
        if before!=s.graph_intervals(nr) or before!=s.graph_arithmetic(nr)[0]:continue
        a,b,c=(base[q,0][2],base[r,0][2],base[r,1][2]) if side else (base[r,0][2],base[r,1][2],base[q,1][2])
        T=dict(base)
        if side:
            T[q,0]=(0,1,r);T[q,1]=(1,1,c);T[r,0]=(0,1,a);T[r,1]=(1,1,b)
        else:
            T[q,0]=(0,1,a);T[q,1]=(1,1,r);T[r,0]=(0,1,b);T[r,1]=(1,1,c)
        status,tick,f,reads=boot(T,150000)
        item=dict(q=q,r=r,side=side,status=status,steps=tick)
        candidates.append(item)
        if status not in ('halt','cycle'):
            alias=f'neutral-{q}-{r}-{side}'
            table=''.join(f'{z} {x} {w} {"R" if d==1 else "L"} {t}\n' for (z,x),(w,d,t) in sorted(T.items()))
            (root/(alias+'.tm')).write_bytes(table.encode());(root/(alias+'.sites.json')).write_bytes(s.compact(nr))
            item.update(stem=alias,table_sha256=hashlib.sha256(table.encode()).hexdigest(),frame=f)
            if status=='scheduler':successful.append(alias)
out=dict(eligible=eligible,cold_eligible=len(candidates),trials=candidates,normalized_frames=successful,seconds=time.monotonic()-start)
(root/'neutral-boot-rotations.json').write_text(json.dumps(out,indent=2))
print(out)

