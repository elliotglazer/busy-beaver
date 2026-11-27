"""Independent arithmetic-bank hygiene and literal bounded-graph checks."""
from pathlib import Path
import json,hashlib,itertools,sys
BASE=Path(__file__).resolve().parent.parent
P=BASE/"q218-baseline-20261127"
bank=json.loads((P/"cantor-cadj-arithmetic-bank.json").read_text())
defs=bank["definitions"]
serial=0
def ex(n,env=None):
    global serial
    env={} if env is None else env
    op=n[0]
    if op=="v":return env.get(n[1],["v",n[1]])
    if op=="c":return n
    if op=="call":
        f=defs[n[1]];args=[ex(a,env) for a in n[2:]]
        assert len(args)==len(f["params"])
        return ex(f["body"],dict(zip(f["params"],args)))
    if op in ("ex_le","all_le"):
        bound=ex(n[2],env);serial+=1;z="review_"+str(serial)
        return [op,z,bound,ex(n[3],dict(env,**{n[1]:["v",z]}))]
    return [op,*[ex(a,env) for a in n[1:]]]
def alpha(n,stack=()):
    op=n[0]
    if op=="v":
        return ("bound",stack[::-1].index(n[1])) if n[1] in stack else ("free",n[1])
    if op=="c":return tuple(n)
    if op in ("ex_le","all_le"):
        return(op,alpha(n[2],stack),alpha(n[3],stack+(n[1],)))
    return(op,*[alpha(a,stack) for a in n[1:]])
def free(n,stack=()):
    if n[0]=="v":return set() if n[1] in stack else {n[1]}
    if n[0]=="c":return set()
    if n[0] in ("ex_le","all_le"):
        assert n[1] not in free(n[2])
        return free(n[2],stack)|free(n[3],stack+(n[1],))
    return set().union(*(free(a,stack) for a in n[1:]))
for name,f in defs.items():
    out=bank["expanded"][name]["body"]
    assert alpha(ex(f["body"]))==alpha(out),name
    assert free(out)<=set(f["params"])

def node(x):
    if x<2:return None
    z=x//2-1;lo=0;hi=z+1
    while hi-lo>1:
        m=(lo+hi)//2
        if m*(m+1)//2<=z:lo=m
        else:hi=m
    t=z-lo*(lo+1)//2;h=lo-t
    return(x%2,h//2,h%2,t)
def lookup(x,u):
    while x>=2:
        c,k,b,x=node(x)
        if k==u:return b
    return 0
def make_trace(x):
    vals=[x]
    while vals[-1]>=2:vals.append(node(vals[-1])[-1])
    W,M,U=1,0,1
    for v in vals[::-1]:
        b=1<<v.bit_length();D=2*b*b;r=b-1+2*b*v
        W,M,U=r+D*W,1+D*M,D*U
    return W,M,U
def fast(name,args):
    if name=="Digit":
        w,a,d,r=args;return a>0 and d>0 and 0<=r<d and w//a%d==r
    if name=="Bit1":
        w,a=args;return a>0 and w//a%2==1
    if name=="Pow2":
        n,=args;return n>0 and n&(n-1)==0
    if name=="NextPower":
        v,b=args;return b==1<<v.bit_length()
    if name=="Color":
        x,c=args;return c in (0,1) and x%2==c
    if name=="Node":
        x,c,k,b,t=args;return c in (0,1) and b in (0,1) and node(x)==(c,k,b,t)
    if name=="Record":
        w,a,v,d=args;b=1<<v.bit_length();r=b-1+2*b*v
        return a>0 and b<=w+1 and r<=w and d==2*b*b and fast("Digit",(w,a,d,r))
    if name=="Trace":
        x,W,M,U=args;return (W,M,U)==make_trace(x)
    if name=="Match":
        x,W,M,U,a,u,l=args
        if l not in (0,1) or not fast("Pow2",(a,)) or not a<U or not fast("Bit1",(M,a)):return False
        qv=W//a;b=1
        while qv&b:b*=2
        v=qv//(2*b)%b;D=2*b*b
        return 2<=v<=x and fast("Record",(W,a,v,D)) and node(v)[1:3]==(u,l)
    if name=="Lookup":
        x,u,l=args;return l in (0,1) and lookup(x,u)==l
    if name=="Rho":
        x,u=args;return bool((x%2)^(u%2)^lookup(x,u))
    raise AssertionError(name)
def value(t,e):
    if t[0]=="v":return e[t[1]]
    if t[0]=="c":return t[1]
    a,b=value(t[1],e),value(t[2],e)
    return a+b if t[0]=="+" else a*b
def holds(f,e):
    op=f[0]
    if op=="call":return fast(f[1],tuple(value(a,e) for a in f[2:]))
    if op=="=":return value(f[1],e)==value(f[2],e)
    if op=="<=":return value(f[1],e)<=value(f[2],e)
    if op=="and":return all(holds(a,e) for a in f[1:])
    if op=="or":return any(holds(a,e) for a in f[1:])
    if op=="not":return not holds(f[1],e)
    if op=="imp":return not holds(f[1],e) or holds(f[2],e)
    seq=(holds(f[3],dict(e,**{f[1]:v})) for v in range(value(f[2],e)+1))
    return any(seq) if op=="ex_le" else all(seq)
def test(name,args):
    f=defs[name];actual=holds(f["body"],dict(zip(f["params"],args)))
    assert actual==fast(name,args),(name,args,actual,fast(name,args))
counts={}
def run(name,tuples):
    n=0
    for args in tuples:test(name,args);n+=1
    counts[name]=n
run("Digit",itertools.product(range(12),range(1,4),range(1,4),range(4)))
run("Bit1",itertools.product(range(32),range(1,9)))
run("Pow2",((n,) for n in range(41)))
run("NextPower",itertools.product(range(12),range(25)))
run("Color",itertools.product(range(32),range(3)))
run("Node",itertools.product(range(16),range(2),range(4),range(2),range(4)))
records=[]
for v in range(5):
    b=1<<v.bit_length();d=2*b*b;r=b-1+2*b*v
    for a in(1,2):
        for delta in(0,1):records.append((a*(d+r)+delta,a,v,d))
run("Record",records)
traces=[]
for x in range(3):
    w,m,U=make_trace(x)
    traces.extend([(x,w,m,U),(x,w,m^1,U),(x,w^1,m,U),(x,w,m,2*U)])
run("Trace",traces)
matches=[]
for x in range(3):
    w,m,U=make_trace(x)
    for a in(0,1,2,4,8,16,32,64):
        for u in range(4):
            for l in range(2):matches.append((x,w,m,U,a,u,l))
run("Match",matches)
run("Lookup",((0,u,l) for u in range(4) for l in range(2)))
run("Rho",itertools.product(range(16),range(16)))
receipt=dict(status="PASS",independent_macro_expansions=len(defs),literal_top_level_graph_cases=counts,
 sources={n:hashlib.sha256((P/n).read_bytes()).hexdigest() for n in
 ["cantor_cadj_arithmetic_bank.py","cantor-cadj-arithmetic-bank.json","cantor_cadj_model.py"]},
 limits="macro calls use independent arithmetic semantics; small top-level bounded formula tests and alpha-hygiene, not arithmetic proof packets")
print(json.dumps(receipt,indent=2))
if len(sys.argv)>1:Path(sys.argv[1]).write_text(json.dumps(receipt,indent=2)+"\n",encoding="utf8")
