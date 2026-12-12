"""Replay the published quotient without SAT. Run with -B, not -O."""
from pathlib import Path
import sys,os,json,tempfile,hashlib
assert __debug__
P=Path(__file__).resolve().parent
COMPILER=Path(sys.argv[1]).resolve()
os.environ["RANK_BACKEND"]="shared"
sys.path.insert(0,str(COMPILER))
import rank as r,check_formula as checker,minimize
I,A,M,N,E,B=r.I,r.A,r.M,r.no,r.ex,r.both
def sentence():
    def edge(c):return r.some('e','f',r.conj(M('x','e'),M('y','e'),M(c,'e')))
    eligible=E('z',B(edge('z'),M('z','i')))
    good=r.each('x','h',r.each('y','h',I(eligible,edge('t'))))
    cofinal=r.each('x','k',r.some('y','h',B(M('x','y'),M('y','k'))))
    part=A('f',E('t',B(E('h',B(cofinal,good)),M('t','i'))))
    tail=B(part,I(M('u','i'),M('u','k')))
    return E('i',A('u',N(A('k',I(tail,N(M('k','i')))))))
def comb(w,seq):
    k=w[-1]
    for v in reversed(w[:-1]):k=seq(v,k)
    return k
pi={int(q):v for q,v in json.loads((P/'projection.json').read_bytes()).items()}
n=len(set(pi.values()))
assert pi[0]==0 and set(pi.values())==set(range(n))
pi[-1]=-1
data=(P/'machine.tm').read_bytes()
table=[[None,None] for _ in range(n)]
for row in data.decode('ascii').splitlines():
    a,b,c,d,e=row.split()
    q,b,w,t=map(int,(a,b,c,e))
    assert 0<=q<n and b in (0,1) and w in (0,1) and d in ('L','R') and 0<=t<=n
    assert table[q][b] is None
    table[q][b]=w,int(d=='R'),t if t<n else -1
assert all(all(v is not None for v in pair)for pair in table)
seen={0};stack=[0]
for q in stack:
    for _,_,t in table[q]:
        if t>=0 and t not in seen:stack.append(t);seen.add(t)
assert len(seen)==n
assert [(q,b)for q in seen for b in (0,1) if table[q][b][2]==-1]==[(156,1)]
def check(rows,used):
    def commutes():
        return all(table[pi[q]][b]==(w,d,pi[t]) for q,b in used for w,d,t in [rows[q][b]])
    assert commutes()
    w,d,t=table[0][0]
    table[0][0]=1-w,d,t
    assert not commutes()
    table[0][0]=w,d,t
    print(len(used),'live arms verified, negative control passed')
    return table,pi
minimize.minimize=check
r.TARGET=checker.TARGET=sentence()
r.presentation='wc'
assert not r.free(r.TARGET)
sys.argv[1:]=['cached']
source=COMPILER/'build.py'
code=source.read_text()
assert code.count('repl=balanced(shape(mode),0)')==1
code=code.replace('repl=balanced(shape(mode),0)','repl=comb(shape(mode),seq)')
with tempfile.TemporaryDirectory(dir=P) as d:
    r.HERE=Path(d)
    exec(compile(code,str(source),'exec'),{'__name__':'__main__','comb':comb})
    assert (r.HERE/'wc-shared-candidate.tm').read_bytes()==data
    assert json.loads((r.HERE/'wc-shared-receipt.json').read_bytes())==json.loads((P/'receipt.json').read_bytes())
print('OK',n,hashlib.sha256(data).hexdigest())
