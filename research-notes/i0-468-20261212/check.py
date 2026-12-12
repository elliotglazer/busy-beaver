"""Independent literal finite simulation. No solver or external input required."""
from pathlib import Path
from hashlib import sha256
from itertools import product

P = Path(__file__).resolve().parent
OLD = '5dc7e6c0cc4091f0f3d8b192ec56c883cd720a71351e535c734ecb03e897a9ff'
def check(ok, detail):
    if not ok:
        raise ValueError(detail)
def parse(name,n):
    raw=(P/name).read_text(encoding='ascii')
    lines=raw.splitlines()
    check(lines[0]=='#! start 0',name)
    table={}
    for line in lines[1:]:
        q,b,w,d,t=line.split()
        q,b,w,t=map(int,(q,b,w,t))
        check((q,b) not in table and 0<=q<n and b in (0,1) and w in (0,1)
              and d in ('L','R') and 0<=t<=n,(name,line))
        table[q,b]=(w,1 if d=='R' else -1,t)
    check(len(table)==2*n,name)
    return table,sha256(raw.encode('ascii')).hexdigest()

def label(q):
    if q==55:
        return 32
    return q-int(q>55)

def verify():
    a,old=parse('zfc-i0-direct-469.tm',469)
    b,new=parse('I0-468.tm',468)
    check(old==OLD,'wrong source')
    check(label(0)==0 and label(469)==468 and set(map(label,range(469)))==set(range(468)),'labels')
    for q,i in a:
        w,d,t=a[q,i]
        if q not in (32,55):
            check(b[label(q),i]==(w,d,label(t)),(q,i))
    for q,p in ((55,0),(32,1)):
        ins=[(k,w,d) for k,(w,d,t) in a.items() if t==q]
        check(len(ins)==1 and ins[0][1:]==(p,1),ins)
        for c in (0,1):
            tape={-1:p,0:c}
            x=0
            r=label(q)
            for j in range(3):
                check(x in tape and r!=468,(q,c,j,x,r))
                tape[x],move,r=b[r,tape[x]]
                x+=move
            w,d,t=a[q,c]
            check((tape,x,r)==({-1:p,0:w},d,label(t)),(q,c,tape,x,r))
            print(f'{q}.{c} tag {p} -> {t} verified in 3 steps')
    print('Verified 469 to 468 path simulation for all tapes from the start state')
    print('SHA-256 with LF endings:',new)
if __name__=='__main__':
    verify()
