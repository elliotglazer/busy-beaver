"""Verify the literal 332-state simulator. Run with Python 3.10+ and no third-party modules."""
import argparse
import hashlib
import json
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent
TABLE = '488604e8719bef9fc0d95be9c2618552f40817b1d19554108963f96430704373'
CERT = 'b77d70f8f5b20996ac9def2cd12ece1b3cce348d39a51c7e1cfa40ccdfa04fa2'
SOURCE = '8c258c075daf5e37cea26129d4273b5c1dd12cd4e9d8fc206dde6704bd5f9771'
BASE = 'be1db915a6f40e37a601d3cb54bc0cf0d9597bdf0c75e97098cf4c201c6d5585'
INC = [79,59,42,26,67,69,49,52,33,89,102]
DEC = [118,106,91,74,56,70,51,36,50,66,103]
KERNEL = set(INC+DEC+[79,96,111,118,124,125,134,117,129])


def content(path, digest):
    data=path.read_bytes()
    assert hashlib.sha256(data).hexdigest()==digest, f'digest mismatch: {path}'
    return data


def parse(data, size):
    rows={}
    for i,line in enumerate(data.decode('ascii').splitlines()):
        q,b,w,d,t=line.split()
        assert (int(q),int(b))==divmod(i,2) and w in ('0','1') and d in ('L','R')
        assert 0<=int(t)<=size
        rows[int(q),int(b)] = int(w), (1 if d=='R' else -1), int(t)
    assert len(rows)==2*size
    return rows


def check_word(tree, word):
    def plus(t,n):
        if isinstance(t,int):return t+n
        if isinstance(t,tuple) and t[0]=='+':return ('+',t[1],t[2]+n)
        return ('+',t,n) if n else t
    def pair4(l,r):
        return 2*(l+r)*(l+r+1)+4*r if isinstance(l,int) and isinstance(r,int) else ('pair4',l,r)
    def normalize(t):
        if not isinstance(t,list):return t
        op,l,r=t
        if op=='+':return plus(normalize(l),r)
        return plus(pair4(normalize(l),normalize(r)),{'I':0,'M':1,'Q':2,'E':3}[op])
    stack=[];reg='incoming'
    for ins in word:
        if ins=='push':
            stack.append(reg);reg=0
        elif ins=='incT':reg=plus(reg,1)
        elif ins=='cons':reg=pair4(stack.pop(),reg)
        else:
            assert ins in ('copyA','copyD','copyH') and reg==0
            reg=ins[-1]
    assert reg==normalize(tree) and stack==['incoming']


def sites_for(cert, source):
    paths=[row[0] for row in source['sites']]
    removed=set(source['removed'])
    cfg=source['cfg'];ops=cert['donorOperations']
    assert len(ops)==305 and all(x[2]==y[1] for x,y in zip(ops,ops[1:]))
    a,b,c,d=cert['compilerCut']
    assert (a,b,c,d)==(0,137,0,523)
    lo,hi=ops[164+a][1],ops[163+b][2]
    blocks=cert['blocks'];word=cert['emitter']
    assert [ops[k][0] for k,_,_ in blocks]+[x[0] for x in ops[164+b:]]==word
    def moved(block):
        k,old,new=block
        _,begin,end=ops[k]
        mapping={}
        for i in range(begin,end):
            if i in removed:continue
            assert paths[i].startswith(old)
            mapping[i]=new+paths[i][len(old):]
        return end,mapping
    copies=[moved(block) for block in blocks]
    firsts=[next(iter(mapping.values())) for _,mapping in copies]
    addresses={}
    def put(p,inst,targets):
        assert p not in addresses
        n=1 if inst[0] in ('jump','halt') else 2
        addresses[p]=inst[:n],[targets[j] for j in inst[n:]]
    for (end,mapping),next_addr in zip(copies,firsts[1:]+[paths[hi]],strict=True):
        targets={**mapping,end:next_addr}
        for i,p in mapping.items():put(p,cfg[i],targets)
    targets={i:p for i,p in enumerate(paths) if i not in removed and not lo<=i<hi}
    targets[lo]=firsts[0]
    for i,p in enumerate(paths):
        if i not in removed and not lo<=i<hi:put(p,cfg[i],targets)
    assert all(nx in addresses for _,out in addresses.values() for nx in out)
    max_jump=0
    for p in addresses:
        seen=set()
        while addresses[p][0][0]=='jump':
            assert p not in seen
            seen.add(p);p=addresses[p][1][0]
        max_jump=max(max_jump,len(seen))
    assert max_jump==3 and addresses['100000'][0]==['dec',8]
    return addresses


def window(addr):
    assert len(addr)<=38 and set(addr)<=set('01')
    tape=(1<<47)-1-(1<<39)-(1<<46)
    for i,b in enumerate(addr):
        if b=='1':tape^=1<<(38-i)
    return tape


def replay(rows, donor, cert, source):
    projection={int(q):v for q,v in cert['kernelProjection'].items()}
    root=projection[157]
    arms=set()
    for q in KERNEL:
        for b in (0,1):
            w,dr,t=donor[q,b]
            assert rows[projection[q],b]==(w,dr,projection[t])
            arms.add((projection[q],b))
    q=h=0;tape=set()
    for _ in range(44269):
        b=int(h in tape);arms.add((q,b))
        w,dr,q=rows[q,b]
        if w:tape.add(h)
        else:tape.discard(h)
        h+=dr
    left=sum(1<<(h-1-x) for x in tape if x<h)
    right=sum(1<<(x-h) for x in tape if x>=h)
    assert (q,h,len(tape),left,right)==(root,-121,186,0x2aaab9fffffffffffffffffffff,0x1f9b7bfefddffff9b27e6dede7e70fc)
    def path(q,h,bits,stop,force=False):
        for tick in range(450):
            if (tick or not force) and stop(q,h):return q,h,bits,tick
            assert q!=332 and 0<=h<47
            bit=(bits>>h)&1
            arms.add((q,bit))
            w,dr,q=rows[q,bit]
            bits^=(w^bit)<<h;h+=dr
        raise ValueError('window escaped its certified time bound')
    sites=sites_for(cert,source)
    assert len({window(p) for p in sites})==len(sites)
    hist=Counter();durations=[]
    for p,(inst,nx) in sites.items():
        op=inst[0];hist[op]+=1
        stop=(lambda q,h:(q,h)==(root,38)) if op=='jump' else (lambda q,h:q==332) if op=='halt' else (lambda q,h:h==0)
        q,h,bits,ticks=path(root,38,window(p),stop,True)
        durations.append(ticks)
        if op=='jump':assert bits==window(nx[0])
        if op in ('inc','dec'):
            assert bits&1 and q==projection[(INC if op=='inc' else DEC)[inst[1]+2]]
            returns=[(117,nx[0])] if op=='inc' else [(129,nx[0]),(117,nx[1])]
            for tag,target in returns:
                _,_,output,ticks=path(projection[tag],1,bits,lambda q,h:(q,h)==(root,38))
                assert output==window(target)
                durations.append(ticks)
    assert hist==dict(inc=3335,dec=2375,jump=630,halt=1)
    assert (len(durations),max(durations))==(14426,142)
    return arms


def main():
    if not __debug__:raise SystemExit('Assertions must be enabled; omit -O.')
    parser=argparse.ArgumentParser()
    parser.add_argument('--mutation-test',action='store_true')
    args=parser.parse_args()
    rows=parse(content(HERE/'machine.tm',TABLE),332)
    donor=parse(content(HERE.parent/'zf192'/'machine.tm',BASE),192)
    cert=json.loads(content(HERE/'physical-certificate.json',CERT))
    source=json.loads(content(HERE.parent/'zf192'/'source.json',SOURCE))
    check_word(cert['gate'],cert['emitter'])
    arms=replay(rows,donor,cert,source)
    assert len(arms)==664
    print(f'332 states, 44269 boot steps, 6341 contextual sites, 14426 windows, 29 register controls, {len(arms)} used physical arms')
    if args.mutation_test:
        def flip(k):
            copy=rows.copy();w,d,t=copy[k];copy[k]=(w^1,d,t);return copy
        try:replay(flip((0,0)),donor,cert,source)
        except (AssertionError,KeyError,ValueError):pass
        else:raise AssertionError('modified used start arm passed')
        unused=sorted(set(rows)-arms)
        if unused:assert replay(flip(unused[0]),donor,cert,source)==arms
        print(f'Mutated used start arm rejected. Unused arms outside the simulation: {len(unused)}. Strict mode pins every byte.')


if __name__=='__main__':main()
