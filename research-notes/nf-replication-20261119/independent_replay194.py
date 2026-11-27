"""Independent Python replay of full literal tapes against register instructions.

No author verifier is imported. Bounded fixtures are evidence, not an
unbounded simulation theorem. The register field convention comes from the
supplied source specification; the literal simulator uses one integer tape.
"""
from pathlib import Path
from collections import Counter
import hashlib,json,random,time

ROOT=Path(__file__).resolve().parent
DATA=ROOT/'NF_AxCount_194'
ORDER=(2,8,1,4,3,7,0,5,6)
CENTER=1024


def read_table(path):
    lines=path.read_text(encoding='utf-8').splitlines()
    start=next(x.split()[-1] for x in lines if x.startswith('#! start '))
    rows=[x.split() for x in lines if x.strip() and not x.startswith('#')]
    labels=sorted({x[0] for x in rows})
    assert 'halt' not in labels
    index={q:i for i,q in enumerate(labels+['halt'])}
    table=[None]*(2*len(labels))
    for q,b,w,d,z in rows:
        assert b in ('0','1') and w in ('0','1') and d in ('L','R')
        i=2*index[q]+int(b)
        assert table[i] is None
        table[i]=(int(w),1 if d=='R' else -1,index[z])
    assert all(x is not None for x in table)
    return table,index,index[start]


SITES=json.loads((DATA/'source.sites.json').read_bytes())
PC={p:i for i,(p,_,_) in enumerate(SITES)}
assert len(PC)==len(SITES)==3443
DEPTH=max(map(len,PC))
TABLE,INDEX,START=read_table(DATA/'candidate.tm')
HALT=INDEX['halt']; ENTRY=INDEX['d:0']
assert HALT==194


def encode(frame):
    pc,h,header,regs,spares=frame
    bits=1<<(h-1)
    for j,b in enumerate(SITES[pc][0]):
        if b=='1':bits|=1<<(h+j)
    bits|=1<<header
    x=header+2
    for n in [regs[r]+1 for r in ORDER]+list(spares):
        assert n>=0
        bits|=((1<<(n+1))-1)<<x
        x+=n+2
    return bits


def cut(path,bit,count):
    for _ in range(count):
        j=path.rfind(bit)
        assert j>=0
        path=path[:j]
    return path


def advance(path,h):
    j=path.rfind('0')
    return (path[:j]+'1',h) if j>=0 else ('',h-1)


def successor(frame):
    pc,h,header,regs,spares=frame
    regs=list(regs);spares=list(spares)
    path,op,a=SITES[pc]
    if op=='CI':
        regs[a]+=1;spares.append(0)
        path,h=advance(path,h)
    elif op=='CD':
        assert regs[a]>=0
        if regs[a]==0:
            if path.endswith('1'):return None
            path=cut(path,'0',1)
        else:
            regs[a]-=1;header+=1
        path,h=advance(path,h)
    elif op=='CC':path=cut(path,'1',a)
    elif op=='CB':path,h=advance(cut(path,'0',a),h)
    else:raise ValueError(op)
    while path not in PC:
        path+='0'
        assert len(path)<=DEPTH
    return PC[path],h,header,regs,spares


def complete(frame,config=None):
    expected=successor(frame)
    if expected is not None:
        want_h=expected[1];want_tape=encode(expected)
    q,h,tape=config if config is not None else (ENTRY,frame[1],encode(frame))
    for ticks in range(1,250001):
        assert q<HALT and 0<h<8192
        mask=1<<h
        b=1 if tape&mask else 0
        w,d,qnext=TABLE[2*q+b]
        tape=tape|mask if w else tape&~mask
        h+=d
        if qnext==HALT:
            assert expected is None and q==INDEX['k:302'] and b==1
            return ticks,expected,(qnext,h,tape)
        q=qnext
        if expected is not None and q==ENTRY and h==want_h and tape==want_tape:
            return ticks,expected,(q,h,tape)
    raise AssertionError(('no complete successor',frame[0],q,h))


def main():
    begin=time.perf_counter()
    counts=Counter();rng=random.Random(19420261119)
    steps=maximum=0
    for pc,(path,op,a) in enumerate(SITES):
        for j in range(24):
            regs=[j]*9 if j<3 else [rng.randrange(32 if j==3 else 2+(j%10)*2) for _ in range(9)]
            if j>=4 and op=='CD':regs[a]=1+rng.randrange(18) if j%2 else 0
            spare_count=j if j<3 else 32 if j==3 else 1+rng.randrange(12)
            spares=[0 if j<3 else rng.randrange(8) for _ in range(spare_count)]
            frame=(pc,CENTER,CENTER+DEPTH+11+(j%4)*9,regs,spares)
            ticks,expected,_=complete(frame)
            steps+=ticks;maximum=max(maximum,ticks)
            counts[op]+=1;counts['frames']+=1
            if expected is None:counts['halt_frames']+=1
            if op=='CD':counts['CD_positive' if regs[a]>0 else 'CD_zero']+=1
        if pc%500==0:print(json.dumps({'source_addresses_checked':pc+1,'literal_steps':steps}),flush=True)

    first=(40,CENTER-1,CENTER-1+32,[-1,0,0,2,0,0,0,0,0],[0]*12)
    safe_path=''.join(map(str,[1,0,1,0,1,0,0,1,0,0,0,1,0,1,0,1,1,0,0,1,0]))
    safe=(PC[safe_path],CENTER-1,CENTER-1+55,[-1,0,0,2,0,0,0,1,0],[0]*36)
    targets={16817:first,57607:safe}
    q,h,tape=START,CENTER,0
    for tick in range(1,57608):
        assert q<HALT
        mask=1<<h;bit=1 if tape&mask else 0
        w,d,q=TABLE[2*q+bit]
        tape=tape|mask if w else tape&~mask
        h+=d
        if tick in targets:
            f=targets[tick]
            assert (q,h,tape)==(ENTRY,f[1],encode(f)),('blank frame mismatch',tick)
    frame=safe;extra=0
    for _ in range(240):
        n,frame,(q,h,tape)=complete(frame,(q,h,tape))
        assert frame is not None
        extra+=n
    result={'working_states':HALT,'transitions':len(TABLE),'source_addresses':len(SITES),
            'fixtures_per_address':24,'random_seed':19420261119,'counts':dict(counts),
            'literal_steps_in_fixtures':steps,'longest_primitive':maximum,
            'blank_exact_frames':[{'step':k,'pc':v[0],'head':v[1]-CENTER,'gap':v[2]-v[1]} for k,v in targets.items()],
            'additional_source_returns':240,'extended_blank_step':57607+extra,
            'elapsed_seconds':time.perf_counter()-begin,
            'scope':'finite complete-tape tests and exact blank startup; not an unbounded simulation proof',
            'sha256':{p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in (DATA/'candidate.tm',DATA/'source.sites.json',Path(__file__))}}
    (ROOT/'independent-replay194.json').write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
    print(json.dumps(result),flush=True)


if __name__=='__main__':main()
