"""Independent replay based on LT164 and PRA147. Use python -I -B -S verify.py."""
from collections import Counter, defaultdict
from functools import lru_cache
from hashlib import sha256
from itertools import product
from pathlib import Path
import sys, re

if not __debug__:
    raise RuntimeError("Assertions must be enabled")

def I(x, y):
    if type(x) is int and type(y) is int:
        return (x + y) * (x + y + 1) + 2*x
    return ('I', x, y)

def succ(x):
    return x + 1 if type(x) is int else ('+', x)

def E(x, y):
    return succ(I(x, y))

def parse(row, A='A', B='B', C='C'):
    stack = []
    for ch in row:
        if ch in 'ZABC':
            stack.append(dict(Z=0, A=A, B=B, C=C)[ch])
        elif ch == '+':
            stack.append(succ(stack.pop()))
        else:
            assert ch == '*'
            y = stack.pop()
            stack.append(I(stack.pop(), y))
    assert len(stack) == 1
    return stack[0]

def verify_boot_rows(words):
    assert 'C' in words[-1]  # every constructor dominates its arguments
    all_boot = [parse(w,k,0,40-k) for k in range(9,-1,-1) for w in words]
    assert E(all_boot[-1],0) > 40
    retained = all_boot[:-2]
    header = E(0,30)
    assert header == 931 and all(t >= 4 for t in retained)
    def cantor(x,y):
        return (x+y)*(x+y+1)//2+y
    assert cantor(6,cantor(2,0)) == 48
    observations = [t+1 for t in retained[::-1]] + [header+1,6]
    assert len(observations) == 10*len(words) and 2 not in observations
    return dict(rows=len(words),letters=sum(map(len,words)),
                retained=len(retained),min_retained=min(retained),
                max_bits=max(t.bit_length() for t in all_boot),
                post_mode_nips=len(observations))

def read_tm(path):
    return parse_tm(path.read_bytes())

def parse_tm(raw):
    t = {}
    for line in raw.decode('ascii').splitlines():
        a,b,w,d,z = line.split()
        k = int(a),int(b)
        assert k not in t and d in ['R','L'] and w in ['0','1']
        t[k] = int(w), (1 if d=='R' else -1), int(z)
    n = len(t)//2
    assert set(t) == set(product(range(n),range(2)))
    assert all(0<=z<=n for w,d,z in t.values())
    assert [(k,w,d) for k,(w,d,z) in t.items() if z==n] == [((44,0),0,-1)]
    reachable = {0}
    for _ in range(n):
        reachable.update(z for (q,b),(_,_,z) in t.items() if q in reachable)
    assert reachable == set(range(n+1))
    return t

def bootstrap(t,steps):
    ones = set()
    head = state = 0
    for _ in range(steps):
        if len(t)==290: observe(state, head, lambda j:int(j in ones), True)
        w, delta, state = t[state,int(head in ones)]
        if w: ones.add(head)
        else: ones.discard(head)
        head += delta
    address = ''.join(str(1-((598>>i)&1)) for i in range(39,-1,-1))
    window = address + '1000101011'
    want = {i-49 for i,b in enumerate(window+'001') if b=='1'}
    for k in range(443): want.add(-50-k)
    h = -50-443-2
    for r in [0,0,9,0,30,0,49]:
        want.update(range(h-r,h+1))
        h -= r+2
    assert head == -10 and state < len(t)//2 and want == ones
    word = sum(int(b)<<i for i,b in enumerate(window))
    return state, head+49, word, len(ones)

def file_contract(t):
    for q in range(7,25):
        assert t[q,1] == (1,-1,q)
        assert t[q,0] == (0,-1,{7:47,16:3}.get(q,q-1))
    assert t[47,1] == (1,-1,47)
    for q in (6,25,26):
        assert t[q,1] == (1,1,q)
    tiles = [
        (47,0,'0',2,-1,'1',1), (2,0,'11',47,-1,'01',1),
        (6,0,'00',26,2,'00',2), (6,0,'01',6,1,'01',3),
        (3,1,'01',6,2,'01',3), (3,1,'11',5,2,'10',7),
        (2,1,'001',5,3,'010',2), (5,1,'01',5,2,'10',5),
        (5,1,'001',5,3,'010',4), (5,1,'0001',25,3,'0011',4),
        (3,0,'0011',25,1,'0101',3),
        (25,0,'01',25,2,'01',2), (25,0,'001',25,3,'001',9),
    ]
    for q,x,initial,end,y,final,m in tiles:
        a = list(map(int,initial))
        for _ in range(m):
            assert 0<=x<len(a)
            a[x],v,q = t[q,a[x]]
            x += v
        assert (q,x,a) == (end,y,list(map(int,final)))
    def ray(regs,pad):
        a = '1'*pad+'00'+''.join('1'*(v+1)+'0' for v in regs)
        return {0}|{-1-i for i,b in enumerate(a) if b=='1'}
    def run(q,regs,pad,expected_q,expected_regs,newpad):
        x=-1
        a=ray(regs,pad)
        for _ in range(10000):
            w,v,q=t[q,int(x in a)]
            if w:a.add(x)
            else:a.discard(x)
            x+=v
            if x==0 and q in (25,26):break
        assert x==0 and q==expected_q and a==ray(expected_regs,newpad)
    samples=0
    for pattern in product((0,1),repeat=8):
        regs = [k*(1+i%3) for i,k in enumerate(pattern)]
        pad = 1+sum(regs)
        for j in range(8):
            after = regs.copy()
            after[j]+=1
            run(8+j,regs,pad,25,after,pad+1)
            after[j]=max(0,regs[j]-1)
            run(17+j,regs,pad,25 if regs[j] else 26,after,pad+bool(regs[j]))
            samples+=2
        if regs[6]:
            after = regs[:7]+[0]
            after[6]-=1
            run(24,regs[:7],pad,25,after,pad)
            samples+=1
    return dict(tiles=len(tiles),file_samples=samples)

def assemble(words):
    """Forward register assembly. Arcs are (success,) or (success,failure)."""
    g=[]
    names={'halt':-1}
    def label(s):
        assert s not in names
        names[s]=len(g)
    def inc(r,n=None):
        g.append((r,(len(g)+1 if n is None else n,)))
    def dec(r,fail,ok=None):
        g.append((r,(len(g)+1 if ok is None else ok,fail)))
    def move(src,dests,next_pc=None):
        p=len(g)
        dec(src,p+1+len(dests) if next_pc is None else next_pc,
            p+1 if dests else p)
        for i,d in enumerate(dests):
            inc(d,p if i+1==len(dests) else None)
    def unpair(r):
        p=len(g)
        dec(r,p+6)
        dec('L',p+3)
        inc('O',p)
        move('O','L')
        inc('L',p)
        move('O',r)
    def pack(dests):
        p=len(g)
        inc('T')
        dec('L',p+3)
        inc('O',p)
        move('T','L')
        dec('L',p+6,p+1)
        move('O',dests)
    def block(w):
        for c in w:
            if c=='*':
                unpair('S')
                pack('TT')
            elif c=='+':
                inc('T')
            else:
                move('S','L')
                pack('S')
                if c!='Z':
                    r='R' if c=='A' else c
                    move(r,'LT')
                    move('L',r)
    label('reset')
    dec('S','clear')
    inc('O')
    move('O','S','fetch')
    label('clear')
    move('T','')
    label('cursor')
    inc('T')
    dec('C','bottom')
    inc('W','cursor')
    label('bottom')
    pack('S')
    label('fetch')
    unpair('W')
    move('L','R')
    unpair('W')
    move('L','B')
    dec('R','observe')
    label('rank')
    dec('R','mode')
    block('Z')
    label('entry')
    block('C*+')
    label('next')
    inc('C')
    for row in words:block(row)
    dec('R','mode','next')
    label('mode')
    block('B*')
    label('compare')
    dec('C','refill')
    dec('T','done','compare')
    label('refill')
    move('B','TT')
    dec('T','done','compare')
    label('done')
    move('B','T')
    dec('C','observe','rank')
    label('observe')
    dec('C','pop')
    dec('C','pop')
    dec('C','halt','pop')
    label('pop')
    move('C','')
    unpair('S')
    move('L','C','reset')
    g=[(r,tuple(names.get(j,j) for j in a)) for r,a in g]
    assert all(-1<=k<len(g) for r,a in g for k in a)
    return g,names

def control(t,words,initial,record=None):
    """Track the complete set of reachable positivity tuples per window.
    The first W is virtually 1. At a successful first-field W test with S>0
    also allow the simultaneous S debit to zero that installation may require.
    """
    graph,names=assemble(words)
    halt=len(t)//2
    slots='OTRBCLSW'
    def bit(r):
        return 1<<slots.index(r)
    stats=Counter()
    @lru_cache(None)
    def route(q,x,u,pc):
        if record is not None:record((q,x,u,pc))
        need_zero=0
        events=0
        stats['phases']+=1
        while True:
            while q!=halt and x!=-1:
                assert 0<=x<50 and events<5000
                if halt==145: observe(q,x,lambda j:(u>>j)&1,False)
                w,v,q=t[q,(u>>x)&1]
                u = (u & ~(1<<x)) | (w<<x)
                x+=v
                events+=1
            assert events>0
            stats['max_span']=max(stats['max_span'],events)
            if q==halt:
                assert pc==-1
                stats['halt_phases']+=1
                return u,need_zero
            assert u&1 and (8<=q<=15 or 17<=q<=24)
            plus=q<=15
            r=slots[q-(8 if plus else 17)]
            if pc!=-1 and r==graph[pc][0] and plus==(len(graph[pc][1])==1):
                return u,need_zero
            assert not plus and r in 'OLC'
            stats['dummy_'+r]+=1
            need_zero |= bit(r)
            q,x=26,0
    q,x,cells,_=initial
    todo=[(q,x,cells,names['entry'],sum(bit(r) for r in 'RCSW'))]
    seen=defaultdict(int)
    tested=set()
    while todo:
        q,x,u,i,mask=todo.pop()
        w,zero=route(q,x,u,i)
        assert not mask&zero
        if i==-1:continue
        if (seen[i,w]>>mask)&1:continue
        seen[i,w]|=1<<mask
        tested.add(i)
        r,arcs=graph[i]
        b=bit(r)
        if len(arcs)==1:
            todo.append((25,0,w,arcs[0],mask|b))
        elif mask&b:
            todo.append((25,0,w,arcs[0],mask))
            todo.append((25,0,w,arcs[0],mask&~b))
            if i==names['fetch'] and mask&bit('S'):
                assert r=='W'
                todo.append((25,0,w,arcs[0],mask&~(b|bit('S'))))
        else:
            todo.append((26,0,w,arcs[1],mask))
    assert tested==set(range(len(graph))) and stats['halt_phases']>=1
    stats.update(sites=len(graph),windows=len(seen),
                 positivity_tuples=sum(m.bit_count() for m in seen.values()))
    return dict(stats)



def check(root, expected, t=None):
    words=(root/'word.txt').read_text('ascii').splitlines()
    if t is None:t=read_tm(root/'machine.tm')
    assert len(t)==2*expected
    steps={144:432108,145:430128,146:433098}[expected]
    cut=bootstrap(t,steps)
    assert cut[:2]==(127,39)
    a=verify_boot_rows(words)
    b=file_contract(t)
    c=control(t,words,cut)
    print(expected,a,b,c)
    assert a['rows']==9 and a['letters']==140 and a['retained']==88
    assert a['min_retained']==342 and a['max_bits']==688
    assert b['tiles']==13 and c['sites']==c['windows']==2044
    assert c['phases']==2808 and c['max_span']==351 and c['positivity_tuples']==140160
    return words

odd_pair=lambda x,y:((x,y),)
Z='Z'
one=(Z,)
A,B,C='ABC'
h=(Z,(C,Z))
s=lambda x:(x,one)
L=lambda x:(x,C)
N=lambda x:(odd_pair(B,x),(C,Z))
d=lambda x,y,z:(odd_pair(y,odd_pair(x,z)),Z)
want=[
 (N(s(A)),L(N(A))),
 (L(h),d(L(Z),L(s(h)),L(B))),
 odd_pair((C,B),((C,A),(B,A))),
 ((odd_pair(B,Z),(C,Z)),B),
 odd_pair((C,A),(odd_pair(B,A),(B,odd_pair(Z,C)))),
 ((B,(A,C)),L((B,A))),
 (B,d(A,A,B)),
 odd_pair((C,B),odd_pair((C,A),(B,A))),
 (odd_pair((B,A),L(B)),(B,odd_pair(A,C))),
]
def reverse_parse(s):
    tokens=iter(reversed(s))
    def read():
        op=next(tokens)
        if op=='+':return read(),
        if op=='*':
            rhs=read()
            return read(),rhs
        assert op in 'ABCZ'
        return op
    x=read()
    assert next(tokens,None) is None
    return x

root=Path(__file__).resolve().parent

changed={74:(7,81),78:(3,69),131:(5,60)}
counts={True:Counter(),False:Counter()}
def relabel(q):
    return 78 if q==131 else q-int(q>131)
def observe(q,x,read,boot):
    if q not in changed or read(x)==0:return
    total,goal=changed[q]
    if not boot: assert x+(2 if q==131 else 1)<50
    a=tuple(read(x+i) for i in range(1,3 if q==131 else 2))
    counts[boot][q,a]+=1
    v,y=relabel(q),x
    for _ in range(total):
        assert x<=y<=x+len(a)
        sym=read(y)
        w,d,v=now[v,sym]
        assert w==sym
        y+=d
    assert (v,y)==(goal,x-1)
now=read_tm(root/'machine.tm')
words=check(root,144)
order=[1,2,3,4,5,0,6,7,8]
assert list(map(reverse_parse,words))==[want[i] for i in order]

def raw(path):return path.read_bytes().replace(b'\r\n',b'\n')
assert sha256(raw(root/'machine.tm')).hexdigest()=='32bf762fc88e2088ad805bd6cadede9bca9be5af09c725e164116938d77d495e'
assert sha256(raw(root/'word.txt')).hexdigest()=='b55edcff1b14adc57919d620c528a9d115c63ca53a208f905725ccc9951fb03f'

# Recover the exact previous table locally. Only the old 132/1 led to 131.
lines=[]
for q,b in product(range(145),range(2)):
    w,d,t=now[relabel(q),b]
    if q in changed and b==1:
        w,d,t=1,-1,changed[q][1]
    elif (q,b)==(132,1):
        assert t==78
        t=131
    elif t>=131:t+=1
    lines.append(f"{q} {b} {w} {'R' if d==1 else 'L'} {t}\n")
before=''.join(lines).encode('ascii')
assert sha256(before).hexdigest()=='c8576df4e9f3b83f3e6270d54605b1b6dcf455468f9a0c36cbe2b615524ea165'
if len(sys.argv)>1:
    previous=Path(sys.argv[1])
    assert raw(previous/'machine.tm')==before
    assert raw(previous/'word.txt')==raw(root/'word.txt')
old=parse_tm(before)
assert check(root,145,old)==words
for (q,b),(w,d,t) in old.items():
    if q in changed and b==1:
        assert (w,d,t)==(1,-1,changed[q][1])
    else:
        assert now[relabel(q),b]==(w,d,relabel(t))
assert counts[True]=={(131,(1,1)):495}
assert counts[False]=={(74,(0,)):75,(78,(0,)):42,(131,(1,1)):27}
for boot in (True,False):
    extra=sum((changed[q][0]-1)*k for (q,a),k in counts[boot].items())
    print("Boot" if boot else "Positivity traversal",dict(counts[boot]),"extra",extra)
assert 430128+495*4==432108
print("PRA144 comparison passed")
