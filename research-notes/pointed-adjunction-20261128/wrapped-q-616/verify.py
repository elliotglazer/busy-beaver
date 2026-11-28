"""Check the retained wrapped-Q physical phase certificate on the literal 616-state table."""
from pathlib import Path
import sys,json,hashlib,gzip,collections
D=Path(__file__).resolve().parent
sys.path.insert(0,str(D.parent.parent/'sat-nf-update-20261128'))
import independent_frames as F
import contracts as sp
from contracts import flow
def invariant(rows):
    es=flow(rows);full=(1<<512)-1;mask=[sum(1<<p for p in range(512) if p>>k&1) for k in range(9)]
    z=[0]*len(rows);z[0]=1<<(1<<1);work=[0]
    while work:
        i=work.pop();bits=z[i];p,o,k=rows[i];pairs=[]
        if o=='CI':pairs=[(False,(bits&mask[k])|((bits&(full^mask[k]))<<(1<<k)))]
        elif o=='CD':
            hi=bits&mask[k];pairs=[(False,hi|(hi>>(1<<k))),(True,bits&(full^mask[k]))]
        else:pairs=[(False,bits)]
        for bit,out in pairs:
            e=es[i,bit]
            if e is None:continue
            j=e[0]
            if out&~z[j]:z[j]|=out;work.append(j)
    return z

def main():
    dense=(D/'machine.tm').read_bytes()
    assert hashlib.sha256(dense).hexdigest()=='d9b859cc4cbfe6137bc14503d0ae80594034441f0050723b942731466d963945'
    native=(D/'named.tm').read_bytes()
    assert hashlib.sha256(native).hexdigest()=='faa943ebfd9ee0f6eb298fe274a7484981d4f242857e97be141c0fc5957da275'
    lines=native.decode().splitlines()
    names=list(dict.fromkeys(l.split()[0] for l in lines[1:]))+['halt']
    ix={q:i for i,q in enumerate(names)}
    assert len(names)==617 and lines[0]=='#! start '+names[0]
    remapped=''.join(f'{ix[q]} {b} {w} {di} {ix[t]}\n' for l in lines[1:] for q,b,w,di,t in [l.split()])
    assert remapped.encode()==dense
    source=(D/'source.sites.json').read_bytes()
    assert hashlib.sha256(source).hexdigest()=='5e0c31a0cfdcc3f7765158c0c98a3849a2485728df7207399f8abf507e6b4a12'
    rows=json.loads(source);z=invariant(rows)
    edges=sp.flow(rows)
    bh=sp.BORROW_HEAD
    assert rows[bh-1][1:]==['CI',4] and edges[bh-1,False]==(bh,0)
    borrow_extra=z[bh+1]&~z[bh-1]
    z[bh-1]|=z[bh+1]
    assert all(z[bh]>>(p|16)&1 for p in range(512) if z[bh-1]>>p&1)
    entry_edges=0
    for (i,branch),edge in edges.items():
        if edge is None or edge[0] not in sp.HEADS or i==edge[0]+2:continue
        h=edge[0];op,k=rows[i][1:]
        for pat in range(512):
            if not z[i]>>pat&1:continue
            if op=='CD' and branch==bool(pat>>k&1):continue
            outs=([pat|(1<<k)] if op=='CI' else [pat,pat&~(1<<k)] if op=='CD' and not branch else [pat])
            for p in outs:
                assert p&2 and not p&128 and not (p&8 and p&16),(i,h,p)
        entry_edges+=1

    # Each rotated/borrowed loop is entered through its head.
    for h in (*sp.HEADS,sp.BORROW_HEAD):
        assert rows[h][1:]==['CD',3] and rows[h+1][1:]==['CI',4] and rows[h+2][1]=='CC'
        assert edges[h,False]==(h+1,0) and edges[h+1,False]==(h+2,0) and edges[h+2,False]==(h,0)
        assert edges[h,True]==((h+3)%len(rows),int(h+3==len(rows)))
        for (pc,_),e in edges.items():
            if e and e[0] in (h+1,h+2):assert h<=pc<=h+2
    table,ids,start=F.read_table(native)
    assert F.exact_boot(D/'boot.json',table,ids,start,rows,55)==67746
    cert=json.loads(gzip.decompress((D/'phases.json.gz').read_bytes()))
    pumps=cert['pumps'];remaining={}
    def key(pc,b,rs,dest,wrap,gd,sd):
        return pc,b,tuple(map(tuple,rs)),dest,wrap,gd,sd
    for pc,b,rs,dest,wrap,gd,sd,clock,actions in cert['cases']:
        k=key(pc,b,rs,dest,wrap,gd,sd)
        remaining.setdefault(k,[]).append((clock,actions))
    for pr,di,context,unit,out,ticks in pumps:
        F.check_pump(table,dict(q=pr,dir=di,context=context,unit=unit,output=out,ticks=ticks))
    checked=0;errors=[]
    mask=[sum(1<<m for m in range(512) if m>>j&1) for j in range(9)]
    def check(pc,b,rs,after,dest,wrap,gd,sd):
        nonlocal checked
        k=key(pc,b,rs,dest,wrap,gd,sd)
        if not remaining.get(k):return 'case requires a finer register partition'
        clock,actions=remaining[k].pop()
        word=F.frame(rows[pc],[(v-1,x) for v,x in rs],55,0)
        sides={-1:collections.deque(word[:1]),1:collections.deque(word[1:])};q=ids['d:0'];d=1;h=[0]*12;tm=[0]*12
        for action in actions:
            if action>0:
                for _ in range(action):
                    bit=F.take(sides[d]);assert isinstance(bit,str)
                    w,di,q=table[q,bit];h[0]+=di;tm[0]+=1
                    if di==d:sides[-d].appendleft(w)
                    else:sides[d].appendleft(w);d=di
            elif action==0:
                side=sides[d];j,unit=side.popleft();bit=side.popleft();assert bit==unit[0]
                side.extendleft(((j,unit[1:]+bit),bit))
            else:
                pr,di,context,unit,out,ticks=pumps[-1-action]
                assert (q,d)==(pr,di)
                j,actual=sides[d].popleft();assert actual==unit
                back=sides[-d]
                for ch in reversed(context):assert F.take(back)==ch
                back.appendleft((j,out[::-1]));back.extendleft(context)
                h[j+1]+=d*len(unit);tm[j+1]+=ticks
        assert tm==clock
        if dest is None:assert q<0
        else:
            assert q==ids['d:0'] and h==[-wrap]+[0]*11
            expected=F.frame(rows[dest],[(v-1,x) for v,x in after],55+gd,sd)
            if d<0:
                ch=F.take(sides[-1]);assert isinstance(ch,str);sides[1].appendleft(ch)
            assert F.ray_value(tuple(sides[-1]))==F.ray_value(tuple(expected[:1]))
            assert F.ray_value(tuple(sides[1]))==F.ray_value(tuple(expected[1:]))
        checked+=1
        return None
    def ordinary(pc,b,bits):
        if not bits or (errors and errors[-1][0]==pc):return
        rs=[(1,False) if not bits&mask[k] else (2,True) if not bits&~mask[k] else (1,True) for k in range(9)]
        p,op,arg=rows[pc];after=rs[:];e=edges[pc,b];dest,wrap=e if e is not None else (None,0)
        if op=='CI':v,x=after[arg];after[arg]=(v+1,x)
        if op=='CD' and not b:v,x=after[arg];after[arg]=(v-1,x)
        err=check(pc,b,rs,after,dest,wrap,wrap+int(op=='CD' and not b),int(op=='CI'))
        if not err:return
        split=next((k for k in (7,3,4,5,0,6,8,1,2) if bits&mask[k] and bits&~mask[k]),None)
        if split is None:
            errors.append([pc,b,hex(bits),err]);return
        ordinary(pc,b,bits&mask[split]);ordinary(pc,b,bits&~mask[split])
    domains=sorted(sp.expected_domains(rows))

    for idx,(pc,mode,b) in enumerate(domains):

        if mode=='ordinary':
            bits=z[pc];op=rows[pc][1];k=rows[pc][2]
            if op=='CD':bits&=~mask[k] if b else mask[k]
            ordinary(pc,b,bits)
        else:
            rs,after,dest,wrap,gd,sd=sp.shape(rows,edges,dict(pc=pc,zero=b,mode=mode,cold=False))
            err=check(pc,b,rs,after,dest,wrap,gd,sd)
            if err:errors.append([pc,mode,err])
        if len(errors)>=100:break

    assert not errors and not any(remaining.values())
    assert (checked,len(pumps),entry_edges,borrow_extra.bit_count())==(8914,20,2,32)
    print('616 states; 67746 initialization steps; 8914 symbolic domains; 20 pumps.')

if __name__=='__main__':
    main()
