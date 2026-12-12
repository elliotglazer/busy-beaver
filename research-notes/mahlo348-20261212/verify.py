"""Replay the published quotient without SAT. Run with -B, not -O."""
from pathlib import Path
import sys,os,json,tempfile,hashlib
assert __debug__
P=Path(__file__).resolve().parent
COMPILER=Path(sys.argv[1]).resolve()
os.environ["RANK_BACKEND"]="shared"
sys.path.insert(0,str(COMPILER))
import rank as r,check_formula as checker,minimize
I,A,M,N,E,B,O=r.I,r.A,r.M,r.no,r.ex,r.both,r.BOT
def reorder(f,seed):
    if not seed:return f
    if f[0]=='all':return A(f[1],reorder(f[2],seed))
    if f[0]!='imp':return f
    l,b=f[1:]
    if b==O and l[0]=='imp' and l[2][0]=='imp' and l[2][2]==O:
        x,y=reorder(l[1],seed),reorder(l[2][1],seed)
        if hashlib.sha256(str((seed,x,y)).encode('ascii')).digest()[0]%2:x,y=y,x
        return B(x,y)
    return I(reorder(l,seed),reorder(b,seed))
def dn(t):
    if t[0]=='all':return A(t[1],dn(t[2]))
    if t[0]!='imp':return t
    l,b=map(dn,t[1:])
    if b==O and l[0]=='imp' and l[2]==O:return l[1]
    return I(l,b)
def synt(z):
    k,d,f,e,s='k','level','family','point','levels'
    def total(t):
        x,p,y,b='x','p','y','bound'
        h=r.each(y,p,N(M(b,y)))
        return r.each(x,t,r.some(p,f,B(M(x,p),r.some(b,t,h))))
    usable=E('z',M('z',e))
    guard=I(N(M(d,k)),M(e,s))
    elem=r.some(e,d,r.conj(total(e),usable,guard))
    reflective=I(total(d),elem)
    top=E(s,B(M(k,s),r.each(d,s,A(f,reflective))))
    carrier=r.each('a',k,r.trans('a'))
    t=E(k,B(carrier,top))
    t=reorder(t,z[0])
    if len(z)>1 and z[1]:t=dn(t)
    assert not r.free(t)
    return t
old=r.emit
def bind_labels(v):
    def emit(t,env,ops):
        if t[0]!='all':return old(t,env,ops)
        _,x,body=t
        live={env[i]for i in r.free(body)-{x}}
        num=next(i for i in range(12) if i not in (6,7,8) and i not in live)
        if x in v and v[x] not in live:num=v[x]
        ops.append('one' if num%2 else 'push')
        ops.extend(['two']*(num//2))
        emit(body,{**env,x:num},ops)
        ops.extend(['imp','two'])
    r.emit=emit
labels,ordering,flags,layout=json.loads((P/"recipe.json").read_bytes())
bind_labels(labels)
def sentence():return synt(ordering)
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
