"""Read back the 159-state machine and check the finite simulation data."""
from collections import Counter, deque
from hashlib import sha256
from pathlib import Path
import json
if not __debug__:
    raise SystemExit('Enable Python assertions.')
ROOT=Path(__file__).resolve().parent
assert sha256((ROOT/'word.txt').read_bytes()).hexdigest()=='3c047b3f6ac74b1ded7254247102256d3121a318dac59a5a1808b00b580c0773'

import re, hashlib
def parse(path):
    raw=(ROOT / path).read_bytes()
    assert hashlib.sha256(raw).hexdigest()=='5cb65eba209196198d03b040b4bc32603ef90e34c0d1bc392b777d875684cb69'
    rows=raw.decode('ascii').splitlines()
    assert len(rows)==159
    machine={}
    for q,row in enumerate(rows):
        assert len(row.split())==2
        for b,tok in enumerate(row.split()):
            if tok=='---':
                assert (q,b)==(101,0)
                continue
            w,d,r=re.fullmatch('([01])([LR])(0|[1-9][0-9]*)',tok).groups()
            assert 0<=int(r)<159
            machine[q,b]=int(w),(-1 if d=='L' else 1),int(r)
    assert len(machine)==317
    return machine


def decode(m,bits):
    window=list(bits)
    # Explore the full window until the first physical boundary, then each distinct return.
    def run(q,h,steps=0):
        while True:
            if steps and q==88:
                assert h==39
                return tuple(window),steps
            if h==0:
                assert window[0]==1 and 9<=q<=25 and q!=17
                return q,steps
            assert 1<=h<=47 and steps<1000
            if (q,window[h]) not in m:
                return None,steps
            w,d,q=m[q,window[h]]
            window[h]=w
            h+=d
            steps+=1
    fst,n=run(88,39)
    if fst is None: return ('stop',),[],[n]
    if type(fst)==tuple: return ('jump',),[fst],[n]
    call=tuple(window)
    delay=[]
    targets=[]
    for ret in ([26] if fst<17 else [27,26]):
        window=list(call)
        target,k=run(ret,1,n)
        delay.append(k)
        targets.append(target)
    return (('add',fst-9) if fst<17 else ('sub',fst-18)),targets,delay

def support(bits,pad,regs):
    assert len(bits)==48 and pad>=0 and len(regs)==8
    left='1'*pad+'00'+''.join('1'*(v+1)+'0' for v in regs)
    return {j-47 for j,b in enumerate(bits) if b} | {-48-j for j,b in enumerate(left) if b=='1'}

def startup(m):
    roots={11960:(19,[9,0,3,0,0,0,0,0]),31584:(74,[3,0,0,0,0,0,0,0]),
           42726:(91,[0,0,0,0,0,0,2,0])}
    seed=tuple((0x7e7fffffffff >> i)&1 for i in range(48))
    tape=set()
    q=x=0
    for step in range(1,max(roots)+1):
        w,d,q=m[q,int(x in tape)]
        if w: tape.add(x)
        else: tape.discard(x)
        x+=d
        if step in roots:
            pad,regs=roots[step]
            assert (q,x)==(88,-8) and tape==support(seed,pad,regs)
            print('Full tape, step',step,'pad',pad,'registers',regs)
    return seed

def test_push(m,words,starts):
    trials=0
    for start in starts:
        for w,y,t,x,pad in ((0,0,0,0,0),(1,0,1,0,0),(0,1,0,0,3),(0,1,0,2,5)):
            u=w+x
            k=t+u+1
            result=u+(k-1)*k//2
            growth=2*w+1+3*u+5*k*(k+1)//2-2*k
            tape=support(words[start],pad,[w,y,t,1,2,3,4,x])
            q,h=88,-8
            for step in range(1,50001):
                bit,d,q=m[q,int(h in tape)]
                if bit: tape.add(h)
                else: tape.discard(h)
                h+=d
                if (q,h)==(88,-8):
                    window=tuple(int(i-47 in tape) for i in range(48))
                    if window==words[start+10]:
                        assert tape==support(window,pad+growth,[result,y,0,1,2,3,4,0])
                        break
                    assert any(window==words[i] for i in range(start,start+8))
            else: raise AssertionError(start)
            trials+=1
    print('Independent direct whole-tape pushes',trials,'including dirty Y and dirty X')


old=(ROOT/'instructions.json').read_bytes()
assert sha256(old).hexdigest()=='cd3f3ece5a09204c582858be8d925f37da6eb9f0a0af58b2d357e84f20c5364d'
outline=json.loads(old)
assert len(outline)==2418
# Identify by full ten-instruction signature, not by supplied positions.
signature=['-W 2 1','+X 0','+T 3','-X 5 4','+Y 2','-T 7 6','+X 5','-X 8 3','-Y 10 9','+W 8']
def instruction(row):
    op,*args=row
    if op in ('jump','stop'): return op, args
    reg,*dests=args
    return {'sub':'-','add':'+'}[op]+'LYTWADNHX'[reg],dests
def signature_at(start):
    return [' '.join([op,*map(lambda v: str(v-start),args)]) for op,args in map(instruction,outline[start:start+10])]
starts=[i for i in range(len(outline)) if signature_at(i)==signature]
assert len(starts)==70 and all(y-x>=10 for x,y in zip(starts,starts[1:]))
print('Push starts',starts)
def graph():
    g=dict(enumerate(map(instruction,outline)))
    # Header site names are local to this reconstruction.
    g.update({18:('-W',[19,21]),19:('-T',[20,19]),20:('+T',[23]),21:('+W',[22]),
              22:('-X',[25,-1]),23:('-H',[25,24]),24:('+T',[2412]),
              2412:('+A',[2413]),2413:('+L',[23])})
    for i in starts:
        g[i+4]=('+W',[i+2])
        g[i+7]=('-X',[i+10,i+3])
        del g[i+8],g[i+9]
    assert all(op not in ('+N','-N') and all(t==-1 or t in g for t in args) for op,args in g.values())
    return g

def arith(m):
    # Check the eight-register arithmetic sweeps.
    wanted={2:('1R4','0L43'),3:('0R27','1L4'),4:('0R7','0R6'),5:('1R26','1L2'),
            6:('0R5','1L6'),7:('0R3','1R7'),43:('1L2','1L43')}
    for b,finish in ((8,43),(17,3)):
        for j in range(9):
            i=b+j
            wanted[i]=('0L'+str(i-1 if j else finish),'1L'+str(i))
    for q,arms in wanted.items():
        for b,tok in enumerate(arms):
            w,d,r=m[q,b]
            assert str(w)+('L' if d<0 else 'R')+str(r)==tok
    for q in (26,27): assert m[q,1]==(1,1,q)

# May-analysis by individual register with bit 1 = possible zero and bit 2 = possible positive.
def guards(g):
    masked={6,22,2308,2309,2320,2373}
    signs={18:[2,1,2,1,1,1,1,1]}
    queue=deque([18])
    def edges(i):
        op,dests=g[i]
        if op=='jump': yield dests[0],signs[i]
        elif op!='stop':
            r='WYTLADHX'.index(op[1])
            for j,t in enumerate(dests):
                vals=signs[i].copy()
                if op[0]=='-':
                    if not vals[r] & (1<<j): continue
                    vals[r]=1 if j==0 else 3
                else: vals[r]=2
                yield t,vals
    while queue:
        i=queue.popleft()
        for t,vals in edges(i):
            assert t in g,(i,t,vals)
            new=[a|b for a,b in zip(signs.get(t,[0]*8),vals)]
            if signs.get(t)!=new:
                signs[t]=new
                queue.append(t)
    for i in masked:
        assert signs[i]['WYTLADHX'.index(g[i][0][1])]==1,(i,signs[i])
    # Check every external incoming edge even on the unpruned graph.
    outside=Counter()
    ingress=[]
    for g0,n in ((dict(enumerate(map(instruction,outline))),10),(g,8)):
        for i in starts:
            ins=[(j,t) for j,(_,args) in g0.items() if not i<=j<i+n for t in args if i<=t<i+n]
            assert ins and all(t==i for j,t in ins)
            if n==8:
                ingress.extend(ins)
                for j,t in ins:
                    for dst,s in edges(j):
                        if dst==t:
                            assert s[1]==s[7]==1,(j,t,s)
                            outside[i]+=1
    assert len(outside)==70 and len(ingress)==sum(outside.values())==71
    assert [j for j,t in ingress if t==2374]==[2320,2369]
    print("May-analysis omitted",sorted(set(g)-set(signs)))
    print('May-analysis covered',len(signs),'sites, forbidden positive branches',sorted(masked),
          'clean Y,X on',sum(outside.values()),'outside edges, multiple entries',[(i,num) for i,num in outside.items() if num>1])

def readback(m,seed,g):
    words={18:seed}
    queue=deque([18])
    count=Counter()
    timings=[]
    extras={}
    while queue:
        i=queue.popleft()
        ins,outputs,cost=decode(m,words[i])
        name=ins[0] if len(ins)==1 else ('+' if ins[0]=='add' else '-')+'WYTLADHX'[ins[1]]
        op,args=g[i]
        assert name==op and len(outputs)==len(args),(i,name,op)
        if name=='stop':
            assert i==7
            print('Site 7 reaches missing arm after',cost[0],'defined moves')
        for j,(t,out,n) in enumerate(zip(args,outputs,cost)):
            assert type(out)==tuple and len(out)==48 and out[0]==1,(i,t,out,n)
            if t==-1:
                extras[i]=out
                continue
            count['jump' if op=='jump' else ('add' if op[0]=='+' else ('positive' if j else 'zero'))]+=1
            timings.append(n)
            if t in words:
                assert words[t]==out,(i,t,op,j,n)
            else:
                words[t]=out
                queue.append(t)
    assert words.keys()==g.keys()
    assert len(set(words.values()))==len(words)
    assert set(extras)=={6,22,2308}
    assert not set(extras.values()).intersection(words.values())
    print('Unique sites',len(words),'continuations',sum(count.values()),count,'window moves',min(timings),max(timings))
    print('Unspecified positive returns (None = off-list)',{i:next((k for k,w in words.items() if w==u),None) for i,u in extras.items()})
    test_push(m,words,starts)

if __name__=='__main__':
    m=parse('machine.txt')
    arith(m)
    s=startup(m)
    g=graph()
    guards(g)
    readback(m,s,g)
    print('PASS')
