from pathlib import Path
import json, hashlib
from collections import defaultdict,Counter,deque
ROOT=Path(__file__).resolve().parents[1]/"zf159-20261210"
assert ROOT.exists()
def graph():
    old=(ROOT/'instructions.json').read_bytes()
    assert hashlib.sha256(old).hexdigest()=='cd3f3ece5a09204c582858be8d925f37da6eb9f0a0af58b2d357e84f20c5364d'
    outline=json.loads(old)
    signature=['-W 2 1','+X 0','+T 3','-X 5 4','+Y 2','-T 7 6','+X 5','-X 8 3','-Y 10 9','+W 8']
    def instruction(row):
        op,*args=row
        if op in ('jump','stop'): return op, args
        reg,*dests=args
        return {'sub':'-','add':'+'}[op]+'LYTWADNHX'[reg],dests
    def signature_at(start):
        return [' '.join([op,*map(lambda v: str(v-start),args)]) for op,args in map(instruction,outline[start:start+10])]
    starts=[i for i in range(len(outline)) if signature_at(i)==signature]
    assert len(starts)==70
    g=dict(enumerate(map(instruction,outline)))
    g.update({18:('-W',[19,21]),19:('-T',[20,19]),20:('+T',[23]),21:('+W',[22]),
              22:('-X',[25,-1]),23:('-H',[25,24]),24:('+T',[2412]),
              2412:('+A',[2413]),2413:('+L',[23])})
    for i in starts:
        g[i+4]=('+W',[i+2])
        g[i+7]=('-X',[i+10,i+3])
        del g[i+8],g[i+9]
    return g
def read(path):
    m=[]
    for i,line in enumerate(Path(path).read_text().splitlines()):
        row=[]
        for t in line.split():
            if t=='---': row.append((0,1,-1))
            else:row.append((int(t[0]),1 if t[1]=='R' else -1,int(t[2:])))
        assert len(row)==2
        m.append(tuple(row))
    return tuple(m)
def pretty(action):
    w,d,t=action
    return '---' if t<0 else f"{w}{'R' if d>0 else 'L'}{t}"
def save(m,path):
    Path(path).write_bytes(''.join(' '.join(map(pretty,r))+'\n' for r in m).encode('ascii'))
    Path(path).with_suffix('.tm').write_bytes(''.join(f"{q} {b} {w} {'R' if d>0 else 'L'} {t if t>=0 else len(m)}\n" for q,row in enumerate(m) for b,(w,d,t) in enumerate(row)).encode('ascii'))
def signs(g,first=[1,1,1,1,1,1,2,1]):
    active={18:first[:]}
    todo=deque([18])
    edges=set()
    while todo:
        i=todo.popleft()
        op,dests=g[i]
        for j,t in enumerate(dests):
            vals=active[i].copy()
            if op!='jump':
                r='WYTLADHX'.index(op[1])
                if op[0]=='-':
                    if not vals[r]&(1<<j): continue
                    vals[r]=1 if j==0 else 3
                else:vals[r]=2
            assert t>=0,(i,t,vals)
            edges.add((i,j))
            new=[a|b for a,b in zip(active.get(t,[0]*8),vals)]
            if active.get(t)!=new:
                active[t]=new
                todo.append(t)
    return active,edges
def apply(x,h,w):
    return x^(1<<h) if w!=(x>>h)&1 else x
def walk(m,q,h,x,dispatch=88,start=False,limit=500,lo=0,hi=48):
    out=[]
    for i in range(limit):
        if q==dispatch and (not start or i):return out,('next',h,x)
        if h==lo:return out,(q,h,x)
        if q==-1:return out,('halt',h,x)
        assert lo<h<hi,(q,h,x,start)
        b=x>>h&1
        out.append((q,b,h,x))
        w,d,q=m[q][b]
        x=apply(x,h,w)
        h+=d
    raise ValueError(q,h,x)
def traces(m,g,filter=True,init=0x7e7fffffffff):
    active,edges=signs(g)
    seed={18:init}
    seq=deque([18])
    tr={}
    while seq:
        i=seq.popleft()
        op,dests=g[i]
        tr[i,-1], (q,h,x)=walk(m,88,39,seed[i],start=True)
        if op=='stop':assert q=='halt';continue
        elif op=='jump':assert q=='next'
        else:assert h==0 and x&1 and q==(9 if op[0]=='+' else 18)+'WYTLADHX'.index(op[1])
        for j,t in enumerate(dests):
            if filter and (i,j) not in edges:continue
            if q=='next':s,y=h,x
            else:
                ret=27 if op[0]=='-' and j==0 else 26
                tr[i,j], (k,s,y)=walk(m,ret,1,x)
                assert k=='next'
            assert s==39
            if t<0:continue
            if t not in seed:
                seed[t]=y
                seq.append(t)
            assert seed[t]==y,(i,j,t)
    return tr,seed
def blank(m,n=42726):
    q=h=0
    tape=set()
    steps=[]
    for i in range(n):
        b=int(h in tape)
        steps.append((q,b,h,None))
        w,d,q=m[q][b]
        if w:tape.add(h)
        else:tape.discard(h)
        h+=d
    return steps,(q,h,tape)
base=read(ROOT/'machine.txt')
g=graph()
arith=set(range(2,28))|{43}
if __name__=='__main__':
    tr,seed=traces(base,g)
    bt,bf=blank(base)
    print(len(tr),len(seed),len(g),bf[:2])
    alls=defaultdict(list)
    for i,steps in tr.items():
        for q,b,h,x in steps:alls[q,b].append((i,h,x))
    bc=Counter(qb[:2] for qb in bt)
    for q,row in enumerate(base):
        print(f"{q:>3}",'  '.join(f"{pretty(t):>6} {len(a):>4} {bc[q,b]:>4} "+str(sorted(set(h for i,h,x in a))) for b,t in enumerate(row) for a in [alls[q,b]]))
    print('Inactive sites',sorted(g.keys()-seed.keys()))
    print('non-arith unused edges', [(q,b) for q in range(len(base)) for b in range(2) if q not in arith and not bc[q,b] and not alls[q,b]])
    print('non-arith blank-only edges', [(q,b) for q in range(len(base)) for b in range(2) if q not in arith and bc[q,b] and not alls[q,b]])
