"""Print the fixed pure WF-cut predicate and check the exact R332 holder.

Nodes are hash-consed to share repeated expansions. The tuple for Q is
(opcode, matrix node, label), the order used in the frozen native syntax.
"""
import hashlib
import itertools
import json
from pathlib import Path
import runpy

here=Path(__file__).resolve().parent
pin=here.parent
source=json.loads((pin/'source-and-covered.json').read_text())
receipt=json.loads((pin/'receipt.json').read_text())
def tuplify(t):
    return tuple(map(tuplify,t)) if isinstance(t,list) else t
term=tuplify(source['term'])
canon=lambda ob:json.dumps(ob,ensure_ascii=True,separators=(',',':')).encode()
assert len(source['word'])==527
assert hashlib.sha256(canon(source['word'])).hexdigest()==receipt['wordSHA256']
assert hashlib.sha256((pin/'machine.tm').read_bytes()).hexdigest()==receipt['sha256']
I=lambda a,b:('I',a,b)
Q=lambda a,b:('Q',b,a)
M=lambda a,b:('M',a,b)
E=lambda a,b:('E',a,b)
N=lambda a:I(a,1)
p='A'
holder=Q(3,I(Q(p,I(E(3,p),Q(3,I(M(3,p),p)))),p))
move=N(Q(1,Q(3,I(M(0,1),I(E(3,3),I(M(1,3),N(I(holder,p))))))))
def occurrences(t,target):
    if t==target:return 1
    if not isinstance(t,tuple):return 0
    return sum(occurrences(v,target) for v in t[1:])
assert occurrences(term,move)==1

nodes=[];ids={}; labels=itertools.count(64)
def node(t):
    if t not in ids:ids[t]=len(nodes); nodes.append(t)
    return ids[t]
imp=lambda a,b:node(('I',a,b))
all_=lambda x,f:node(('Q',f,x))
raw=lambda a,b:node(('M',a,b))
F=all_(0,raw(0,0))
neg=lambda f:imp(f,F)
def both(*items):
    out=items[-1]
    for a in reversed(items[:-1]):out=neg(imp(a,neg(out)))
    return out
either=lambda a,b:imp(neg(a),b)
iff=lambda a,b:both(imp(a,b),imp(b,a))
def forall(fn):
    x=next(labels);return all_(x,fn(x))
def exists(fn):return neg(forall(lambda x:neg(fn(x))))
def some(x,f):return neg(all_(x,neg(f)))
def eq(a,b):
    return both(all_(7,iff(raw(7,a),raw(7,b))),all_(7,iff(raw(a,7),raw(b,7))))
def mem(a,b):
    return some(8,some(9,both(eq(a,8),eq(b,9),raw(8,9))))

def mark(a):return exists(lambda e:both(mem(e,a),forall(lambda z:neg(mem(z,e)))))
def msing(s,a):return both(mark(s),forall(lambda t:iff(both(mem(t,s),mark(t)),eq(t,a))))
def mdoub(s,a,b):return both(mark(s),forall(lambda t:iff(both(mem(t,s),mark(t)),either(eq(t,a),eq(t,b)))))
def mpair(o,a,b):
    return both(mark(o),forall(lambda t:imp(both(mem(t,o),mark(t)),either(msing(t,a),mdoub(t,a,b)))),
                exists(lambda t:both(mem(t,o),msing(t,a))),exists(lambda t:both(mem(t,o),mdoub(t,a,b))))
def pairin(B,a,b):return exists(lambda o:both(mem(o,B),mpair(o,a,b)))
def bisim(B):
    def bf(x,y):
        ab=forall(lambda a:imp(both(mem(a,x),mark(a)),exists(lambda b:
            both(mem(b,y),mark(b),either(eq(a,b),pairin(B,a,b))))))
        ba=forall(lambda b:imp(both(mem(b,y),mark(b)),exists(lambda a:
            both(mem(a,x),mark(a),either(eq(a,b),pairin(B,a,b))))))
        return both(ab,ba)
    return forall(lambda x:forall(lambda y:imp(pairin(B,x,y),bf(x,y))))
def bisimilar(x,y):return either(eq(x,y),exists(lambda B:both(bisim(B),pairin(B,x,y))))
def qmem(x,y):return exists(lambda z:both(mem(z,y),mark(z),bisimilar(x,z)))
def qa(fn):return forall(lambda x:imp(mark(x),fn(x)))
def qe(fn):return exists(lambda x:both(mark(x),fn(x)))
def trans(T):return qa(lambda y:imp(qmem(y,T),qa(lambda z:imp(qmem(z,y),qmem(z,T)))))
def wfset(T):
    return qa(lambda S:imp(both(qa(lambda z:imp(qmem(z,S),qmem(z,T))),qe(lambda z:qmem(z,S))),
        qe(lambda m:both(qmem(m,S),qa(lambda z:imp(qmem(z,S),neg(qmem(z,m))))))))
def predicate(x):return imp(mark(x),qe(lambda T:both(qmem(x,T),trans(T),wfset(T))))

root=predicate(3)
all_labels={v for op,a,b in nodes for v in ((a,b) if op=='M' else (b,) if op=='Q' else ())}
cap=max(all_labels)+100
codes=[]; fv=[]
def clipped_code(a,b,tag):return min(cap,4*((a+b)*(a+b+1)//2+b)+tag)
for op,a,b in nodes:
    if op=='M':v=clipped_code(a,b,1); f={a,b}
    elif op=='I':v=clipped_code(codes[a],codes[b],0);f=fv[a]|fv[b]
    elif op=='Q':v=clipped_code(codes[a],b,2);f=fv[a]-{b}
    else:raise ValueError(op)
    codes.append(v);fv.append(f)
assert fv[root]=={3} and codes[root]==cap
stats={'states':receipt['states'],'tableSHA256':receipt['sha256'],'gateOps':len(source['word']),
    'matrixNodes':len(nodes),'matrixSHA256':hashlib.sha256(canon([root,nodes])).hexdigest(),
    'maxMatrixLabel':max(all_labels),'matrixCodeAtLeast':cap,'freeLabels':sorted(fv[root]),
    'nativeMembershipEqualityTags':sum(t[0]=='E' for t in nodes)}
print(json.dumps(stats))
