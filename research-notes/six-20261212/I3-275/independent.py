"""Independent I3 comparison using integer half tapes, starting with the two tables only."""
import sys, hashlib, json
from collections import Counter
from pathlib import Path
if not __debug__: raise RuntimeError("Enable Python assertions")
def parse(f,n):
    rows={}
    for line in Path(f).read_text(encoding='utf-8-sig').splitlines():
        if not line.strip() or line.startswith('#'): continue
        q,b,w,d,t=line.split()
        q,b,w,t=map(int,(q,b,w,t))
        assert (q,b) not in rows and 0<=q<n and d in ('R','L') and b in (0,1) and w in (0,1) and 0<=t<=n
        rows[q,b]=(w,d=='R',t)
    assert len(rows)==n*2
    return [rows[q,b] for q in range(n) for b in range(2)]
def step(t,q,l,r):
    w,right,q=t[2*q+(r&1)]
    if right:return (q,(l<<1)+w,r>>1)
    return (q,l>>1,((r&~1)<<1)+2*w+(l&1))
def launch(t):
    q=l=r=0
    for i in range(106890):q,l,r=step(t,q,l,r)
    assert (q,l,r)==(78,125,int(('1'*198+'0'+'01'*11)[::-1],2))
    return l,r
INC=(56,22,36,51,63,19,31,45,42,57,34)
DEC=(28,43,10,14,25,23,37,52,18,30,44)
W=64
full=(1<<W)-1
def graph(t):
    n=len(t)//2
    limit=0
    def walk(q,l,r,pos):
        nonlocal limit
        for i in range(1,400):
            assert -7<=pos<W
            right=t[q*2+(r&1)][1]
            q,l,r=step(t,q,l,r)
            pos+=1 if right else -1
            if q==n or q==78 or pos==W:
                limit=max(limit,i)
                if q==n:return q,-1
                if q==78:
                    assert pos==0 and l==125 and r.bit_length()==W
                    return q,r
                assert r==0 and l>>W==125 and l&255==255
                return q,l
        raise ValueError('long header')
    def event(adr):
        q,l=walk(78,125,adr,0)
        if q==n:return 'halt',()
        if q==78:return 'jump',(l,)
        assert q in INC or q in DEC
        def resume(s):
            v,z=walk(s,l>>1,l&1,W-1)
            assert v==78
            return z
        if q in INC:return '+'+str(INC.index(q)),(resume(83),)
        return '-'+str(DEC.index(q)),(resume(71),resume(83))
    queue=[full]
    pending={full}
    result={}
    for p in queue:
        m,nx=event(p)
        result[p]=(m,nx)
        for z in nx:
            if z not in pending:queue.append(z);pending.add(z)
        assert len(queue)<=12000
    order=sorted(result,key=lambda p:format(p,'064b')[::-1],reverse=True)
    where={k:i for i,k in enumerate(order)}
    program=[(result[k][0],tuple(where[z] for z in result[k][1])) for k in order]
    return program,{'sites':len(program),'cases':dict(Counter(m[0] for m,nx in program)),'depth':max((p^full).bit_length()for p in queue),'longest_leg':limit}

def check(first, second):
    old,new=parse(first,276),parse(second,275)
    def digest(rows):
        text=''.join(f"{i//2} {i%2} {w} {'R' if d else 'L'} {q}\n" for i,(w,d,q) in enumerate(rows))
        return hashlib.sha256(text.encode('ascii')).hexdigest()
    assert digest(old)=='152b72a2554fac966260ba52ccb1bd618dd3a2e64a4ae1cd20fef35fe974a6c9'
    assert digest(new)=='dc2231941e2ce809ef1b51de2764e40d18c5e5fa35f4cda9f7c7a90b47d9969f'
    unmap=lambda q:q+(q>=254)
    changed=[]
    for i,(w,d,q) in enumerate(new):
        k=unmap(i//2)
        if old[2*k+i%2]!=(w,d,unmap(q)):changed.append((k,i%2,unmap(q)))
    assert all(k in (246,250,258,261) for k,_,_ in changed)
    assert launch(old)==launch(new)
    before,stat1=graph(old)
    after,stat2=graph(new)
    assert len(before)==11130 and len(after)==11172
    # Local pieces in the original dispatch. For every internal edge, keep
    # its offset from the start of the piece. Target len(piece) is its exit.
    def piece(g,start,size):
        ops=[]
        for operation,exits in g[start:start+size]:
            assert all(start<=v<=start+size for v in exits)
            ops.append((operation,tuple(v-start for v in exits)))
        assert len(ops)==size
        return ops
    unit=[('+1',(1,))]
    compare=piece(before,5262,18)
    guarded=piece(before,5428,74)
    def compile_word(w):
        code=[]
        for x in w:
            if x=='d':block=guarded
            else:
                u,v={'n':(2,3),'N':(3,3),'v':(2,4),'J':(1,0),'p':(3,4)}[x]
                for b in [unit]*u+[compare]+[unit]*v+[compare]:
                    off=len(code)
                    code.extend((m,tuple(k+off for k in exits))for m,exits in b)
                continue
            off=len(code)
            code.extend((m,tuple(k+off for k in exits))for m,exits in block)
        return code
    A=5260
    l,r="nNNpdJpJnd","nNNpvJpdJnd"
    assert piece(before,A,474)==compile_word(l)
    assert piece(after,A,516)==compile_word(r)
    def shift(k):
        assert not A<k<A+474
        return k+42 if k>=A+474 else k
    ins=[]
    for i,(m,exits)in enumerate(before):
        if A<=i<A+474:continue
        if A in exits:ins.append(i)
        assert after[shift(i)]==(m,tuple(shift(k) for k in exits))
    assert ins==[5258]
    return {'status':'PASS','changed_arrows_before_relabelling':changed,'boot_steps':106890,
            'original':stat1,'replacement':stat2,'start':A,'incoming':ins,
            'old_dispatch':l,'new_dispatch':r,'identical_outside_sites':len(before)-474}
if __name__=='__main__':
    print(json.dumps(check(*sys.argv[1:]),indent=2))

