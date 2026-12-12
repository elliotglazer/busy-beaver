"""Bind an actual stride-three table, postfix word and supported adjunction gate.

Python 3.11+, arguments machine.tm word.txt [optional folder with arithmetic.py]
Use the unmodified PA141 arithmetic.py in the third argument.
The theorem is conditional on the paper proofs of that register compiler,
the exterior induction, the logical gate and its reverse translation.
"""
from pathlib import Path
from hashlib import sha256
from collections import Counter,deque
import importlib.util
import json
from itertools import product
import sys

HERE = Path(__file__).resolve().parent
SRC = HERE/"research-notes/pa141-20261210"
P = [None,2,0,4,5,6,7,1,3]


def get_program(word,src=SRC):
    path=Path(src)/"arithmetic.py"
    assert sha256(path.read_bytes().replace(b"\r\n",b"\n")).hexdigest()=="e64e3c41ddec9d3c85babf8cf061b9dd721da0cbaf636dbc714bf2d5c514be31"
    spec=importlib.util.spec_from_file_location("ref141",path)
    a=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(a)
    return a.program(word,0)


def I(a,b):return ("I",a,b)
def succ(a):return ("s",a)
def Q(i,a):return succ(I(a,i))
def M(i,d):return succ(succ(I(i,d)))
def show(x,names):
    if x in names: return names[x]
    assert x[0]=="I", x
    return "("+show(x[1],names)+" -> "+show(x[2],names)+")"


def parse_word(w):
    c,h,d,v,u,j,t="chdvujt"
    a,b,g=v,u,t
    stack=[]
    phase=0
    assert w.endswith("GF")
    for op in w[:-2]:
        if op in "ADHP":
            stack.append(g)
            g={"A":c,"D":b,"H":a,"P":0}[op]
        elif op=="R":
            assert phase==0 and (a,b)==(v,u)
            a,b=h,0
            phase=1
        elif op=="X":
            assert phase in (1,2)
            b=j if phase==1 else d
            phase+=1
        elif op=="i":g=succ(g)
        else:
            assert op=="C"
            g=I(stack.pop(),g)
    assert (phase,a,b)==(3,h,d)
    O=I(I(I(c,j),d),I(I(d,c),I(h,c)))
    B=I(Q(d,Q(c,I(I(Q(d,c),h),h))),I(I(Q(d,Q(c,Q(d,h))),I(h,c)),c))
    assert stack==[t,Q(u,v),O,B]
    x,y,z,r=M(h,d),M(c,d),M(d,d),Q(c,h)
    # Locate L and point using their structural positions, then rebuild
    # the whole gate and require exact equality.
    L=g[1][2][1][1][1][1][1]
    point=g[1][2][1][1][2][1]
    assert g==I(I(I(x,Q(c,x)),Q(c,I(Q(d,L),I(point,c)))),I(d,c))
    names={x:"x",y:"y",z:"z",r:"r",c:"C",h:"H"}
    return L,point,names


def ev(term,vals):
    if term in vals:return vals[term]
    assert term[0]=="I"
    return not ev(term[1],vals) or ev(term[2],vals)


def matrix(word):
    L,point,names=parse_word(word)
    cases=0
    for x,y,z,r,c,h in product([False,True],repeat=6):
        vals=dict(zip(names,(x,y,z,r,c,h)))
        if r and not h:
            continue
        cases+=1
        val=ev(L,vals)
        # Sufficient conditions in the direct interpretation.
        if z and (not y or x) and (not x or not r or y):
            assert val, ("direct gate",vals)
        if not y or r:
            assert ev(point,vals), ("direct point",vals)
        # Reverse-direction tests at all active placements.
        if not c:
            if x==z and r and val:
                assert y, ("empty",vals)
            if r and val:
                assert y==x, ("copy",vals)
            if val:
                assert (not y or x) and (not x or not r or y), ("retention",vals)
            if not h and ev(point,vals):
                assert not y, ("point",vals)
    return dict(matrix=show(L,names),point=show(point,names),logical_cases=cases)


def read(raw):
    g={}
    for line in raw.splitlines():
        q,b,w,s,j=line.decode().split()
        q,b,w,j=map(int,(q,b,w,j))
        assert (q,b) not in g and s in ['L','R'] and w in [0,1]
        g[q,b]=(w,1 if s=='R' else -1,j)
    n=len(g)//2
    assert set(g)==set(product(range(n),range(2)))
    assert all(0<=j<=n for (w,d,j) in g.values())
    return g


def end(t):
    count=len(t)//2
    return count


def engine():
    k={2:((1,1,4),(0,-1,41)),3:((0,1,27),(1,-1,4)),
       4:((0,1,7),(0,1,6)),5:((1,1,26),(1,-1,2)),
       6:((0,1,5),(1,-1,6)),7:((0,1,3),(1,1,7)),
       41:((1,-1,2),(1,-1,41))}
    for q in range(8,26):
        k[q]=((0,-1,{8:41,17:3}.get(q,q-1)),(1,-1,q))
    return {(q,i):a for q,v in k.items() for i,a in enumerate(v)}|{(26,1):(1,1,26),(27,1):(1,1,27)}


def startup(t,steps=11832):
    q=h=0
    tape=set()
    used=set()
    freq=Counter()
    for i in range(steps):
        sym=int(h in tape)
        freq[q,sym]+=1;used.add((q,sym))
        wr,d,q=t[q,sym]
        if wr:tape.add(h)
        else:tape.discard(h)
        h+=d
    word="1"*19+"00"+"".join("1"*(v+1)+"0" for v in [9,0,3,0,0,0,0,0])
    assert q==57 and h==-8
    assert tape==set(range(h-39,h))|set(range(h+2,h+8))|{h-40-j for j,b in enumerate(word) if b=="1"}
    frame=tuple(int(i+h-39 in tape) for i in range(48))
    return frame,used,freq


def window(t,prog,frame):
    seen=set()
    costs=[]
    traces=Counter()
    contexts={}
    done={}
    queue=deque()
    def push(pc,frame):
        steps=0
        while prog[pc][0]=="j":
            steps+=1
            assert steps<=len(prog)
            pc=prog[pc][2][0]
        key=pc,frame
        if key not in seen:
            seen.add(key)
            queue.append(key)
    def leg(q,h,frame,back):
        strip=list(frame)
        for cost in range(1,1025):
            sym=strip[h]
            traces[q,sym]+=1
            wr,d,q=t[q,sym]
            strip[h]=wr
            h+=d
            assert 0<=h<48
            if ((q,h)==(57,39) if back else (q==end(t) or h==0)):
                costs.append(cost)
                return q,tuple(strip)
        raise AssertionError("window cycle")
    push(21,frame)
    while queue:
        assert len(seen)<100000
        pc,frame=queue.popleft()
        op,r,ds=prog[pc]
        s,out=leg(57,39,frame,False)
        if op=="h":
            assert s==end(t) and not ds
            continue
        assert s==(9 if op=="i" else 18)+P[r] and out[0]==1,(pc,s,r)
        assert len(ds)==1+(op=="d")
        result=[]
        for j,pc1 in enumerate(ds):
            s2,a=leg(26+j,0,out,True)
            push(pc1,a)
            result.append(a)
        if frame in done:
            assert done[frame]==(s,result)
        done[frame]=s,result
    assert {pc for pc,a in seen}=={pc for pc,(op,r,d) in enumerate(prog) if op!="j"}
    return traces,dict(contexts=len(seen),distinct_frames=len(done),legs=len(costs),max_leg=max(costs),total=sum(costs))


def inspect(raw,word,src=SRC):
    t=read(raw)
    assert all(t[e]==a for e,a in engine().items())
    frame,cold,counts=startup(t)
    prog=get_program(word,src)
    hot,r=window(t,prog,frame)
    r.update(matrix(word))
    r.update(source_sites=len(prog), working_states=end(t), sha256=sha256(raw).hexdigest(),
             word=word, cold_only=sorted(cold-set(hot)-set(engine())),
             unused=sorted(set(t)-cold-set(hot)-set(engine())))
    return r

if __name__=="__main__":
    assert __debug__
    raw=Path(sys.argv[1]).read_bytes().replace(b"\r\n",b"\n")
    r=inspect(raw,Path(sys.argv[2]).read_text().strip(),sys.argv[3] if len(sys.argv)>3 else SRC)
    print(json.dumps(r,indent=2))
