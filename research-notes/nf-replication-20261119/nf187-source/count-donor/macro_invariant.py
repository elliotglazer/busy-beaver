"""Local sign/small-value abstract execution with proved macro-entry assertions."""
import abstract_regs as ar
from collections import deque
import re,json,sys
f=ar.f;g=ar.g;out=ar.out
K=int(sys.argv[1]) if len(sys.argv)>1 else 8
allbits=(1<<(K+1))-1;hi=1<<K
unknown=(0,K);zero=(0,0)
def num(n):return min(n,K),min(n,K)
def rng(ab):return ((1<<(ab[1]-ab[0]+1))-1)<<ab[0]
def pair(x,y):return (x+y)*(x+y+1)//2+y
def comb(x,y,tag,mult=2):
    return tuple(min(K,mult*pair(a,b)+tag) for a,b in zip(x,y))
def tokens(i):
    return re.findall(r"\.(\w+)",re.search(r"def tokens"+str(i)+r" : List Macro :=\s*\[([^\]]+)\]",f.batch).group(1))
logical=tokens(0);logical[2],logical[3]=logical[3],logical[2]
program=["read5"]+logical+tokens(1)+tokens(5)[:4]+["pairpad"]+tokens(5)[4:]+sum([tokens(i) for i in (2,3,9,6,7,4)],[])
top=unknown;stack=[];packed=unknown
bounds={};pc=40
for t in program:
    m=f.macro[t] if t!="pairpad" else None
    n=len(f.flatten(m,"")) if m is not None else 2
    bounds[pc]=(pc+n,top,packed,t)
    # Every outside predecessor enters this macro at its beginning.
    # Its mathematical contract restores R6,R7 zero.
    if t.startswith("push"):
        stack.append((top,packed));packed=comb(top,packed,0,1)
        top=zero if t=="push0" else unknown
    elif t=="incTop":top=tuple(min(K,a+1) for a in top)
    elif t in ("ap","eqn","imp","witness"):
        left,packed=stack.pop()
        top=comb(left,top,{"ap":1,"eqn":1,"imp":0,"witness":2}[t])
    pc+=n
end=pc
print("macro extent",len(bounds),end)
def successors(c):return c[2:4] if c[0]=="CD" else (c[-1],)
for s,(e,*_) in bounds.items():
    for j in range(s,e):
        if j==747:continue
        assert all(s<=v<=e for v in successors(g[j])),(s,e,j,g[j])
for i,c in enumerate(g):
    if not 40<=i<end:assert all(j<=40 or j>=end for j in successors(c))
def local(s,e,top,stack):
    start=(allbits,rng(top),rng(stack),allbits,allbits,allbits,1,1,allbits)
    seen={s:start};work=deque([s])
    while work:
        i=work.popleft();v=seen[i];c=g[i]
        def add(j,r=None,x=None):
            if j==e:return
            assert s<=j<e
            if r==0:x=allbits
            w=v if r is None else v[:r]+(x,)+v[r+1:]
            old=seen.get(j);nxt=w if old is None else tuple(a|b for a,b in zip(old,w))
            if old!=nxt:seen[j]=nxt;work.append(j)
        if c[0]=="J":add(c[1]);continue
        r=c[1];x=v[r]
        if c[0]=="CI":add(c[2],r,(x<<1)&allbits | (x&hi))
        else:
            if x&1 and not c[4]:add(c[2],r,1)
            if x&~1:add(c[3],r,(x>>1)|(x&hi))
    return seen
dead=set();conditional=[]
from collections import Counter
by=Counter()
for s,(e,t,h,name) in bounds.items():
    seen=local(s,e,t,h)
    d=set(range(s,e))-seen.keys();dead|=d;by[name]+=len(d)
    for i,v in seen.items():
        c=g[i]
        if c[0]=="CD":
            x=v[c[1]]
            if x==1 or not x&1:conditional.append((i,"zero" if x==1 else "positive"))
print("dead",len(dead),by,"one-direction",len(conditional))
rows=ar.rows
(out/"macro.live.json").write_bytes((json.dumps([r for i,r in enumerate(rows) if i not in dead],separators=(",",":"))+"\n").encode())
(out/"macro-invariant.json").write_text(json.dumps({"K":K,"bounds":bounds,"dead":sorted(dead),"one_direction":conditional},indent=2)+"\n")

for s,(e,t,h,name) in bounds.items():
    for target in (569,747,2628):
        if s<=target<e:print("branch regs",target,local(s,e,t,h)[target])
