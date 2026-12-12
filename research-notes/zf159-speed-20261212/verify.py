"""Run with Python 3 in this folder."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from model import *
expected=blank(base)[1]
def early(m,limit=50000):
    q=h=0
    tape=set()
    a=Counter()
    for step in range(limit):
        b=int(h in tape)
        if (q,b)==(6,1):assert h-1 not in tape
        if (q,b)==(28,0):assert h-1 in tape
        a[q,b]+=1
        w,d,q=m[q][b]
        if w:tape.add(h)
        else:tape.discard(h)
        h+=d
        if q==88 and h==expected[1] and tape==expected[2]:
            return step+1,a
        if q<0:break
    raise ValueError("clean frame unreachable in tested prefix")
def score(m):
    tr,s=traces(m,g)
    step,a=early(m)
    t=sum(map(len,tr.values()))
    use={z[:2] for p in tr.values()for z in p}|set(a)|{(q,b)for q in arith for b in (0,1)}
    return (step,t,a[6,1],a[28,0],len(s),len(tr),len(use))
if __name__=='__main__':
    assert __debug__
    print('steps-to-frame, dispatcher steps, q6 visits, q28 visits, sites, paths, arms')
    x=score(base);print('base',x)
    v=[list(row) for row in base];v[6][1]=(1,-1,2);v[28][0]=(1,1,28)
    w=tuple(map(tuple,v))
    print('sweep',score(w))
    if '-w' in sys.argv:save(w,'sweep159.txt')
    assert w==read('sweep159.txt')
    assert early(w)[0]==x[0]-2*sum(x[2:4])
    tr,s=traces(w,g)
    assert s==traces(base,g)[1]
    assert all(x>>(h-1)&1 for p in tr.values()for q,b,h,x in p if q==28 and b==0)
    for file in [Path('fast159.txt')]:
        z=read(file)
        assert len(z)==159
        assert all(z[q]==w[q]for q in arith)
        tr,ss=traces(z,g)
        assert ss==s
        for k,p in tr.items():
            assert all(x>>(h-1)&1 for q,b,h,x in p if q==28 and b==0)
            if k[1]==-1 and g[k[0]][0]!='stop':
                q,b,h,x=p[-1]
                assert x>>40==0x7e
        print(file,score(z))
        import importlib.util
        spec=importlib.util.spec_from_file_location("reference",ROOT/"verify.py")
        ref=importlib.util.module_from_spec(spec);spec.loader.exec_module(ref)
        old=ref.parse('machine.txt')
        ref.arith(old)
        vz={(q,b):v for q,row in enumerate(z)for b,v in enumerate(row) if v[-1]>=0}
        assert len(vz)==317 and (101,0) not in vz
        assert all(vz[q,b]==old[q,b]for q in arith for b in (0,1) if (q,b)!=(6,1))
        assert vz[6,1]==(1,-1,2)
        assert {a for a,v in vz.items()if v[2]==6}=={(4,1)}
        assert {a for a,v in vz.items()if v[2]==28}=={(27,0),(28,0)}
        assert vz[27,0]==vz[28,0]==(1,1,28)
        seed=tuple(0x7e7fffffffff>>h&1 for h in range(48))
        assert expected==(88,-8,ref.support(seed,91,[0,0,0,0,0,0,2,0]))
        assert ref.graph()==g
        ref.guards(g)
        ref.readback(vz,seed,g)
        t,sz=traces(z,g,filter=False)
        tb,sb=traces(base,g,filter=False)
        assert sz==sb and len(sz)==2278
        lens=lambda tr:sum(map(len,tr.values()))
        print('All sites and all paths',len(sz),len(t),lens(tb),lens(t))
        delta=Counter();before=[];after=[]
        for i,x in sz.items():
            word=tuple(x>>h&1 for h in range(48))
            oo=ref.decode(old,word);nn=ref.decode(vz,word)
            assert oo[:2]==nn[:2]
            before.extend(oo[2]);after.extend(nn[2])
            delta.update(x-y for x,y in zip(oo[2],nn[2]))
        print('Savings distribution per branch',delta)
        assert min(delta)>=0 and sum(delta.values())==3269
        print('Dispatcher costs sum and maximum',sum(before),max(before),sum(after),max(after))
        assert sum(after)<sum(before)
        assert len(z)==len(base)
        mt=file.with_suffix('.tm').read_text().splitlines()
        assert len(mt)==2*len(z)
        for j,line in enumerate(mt):
            q,b=divmod(j,2)
            w,d,r=z[q][b]
            assert line.split()==[str(q),str(b),str(w),'L' if d<0 else 'R',str(len(z)if r<0 else r)]
        print('sha256',hashlib.sha256(file.read_bytes()).hexdigest())
