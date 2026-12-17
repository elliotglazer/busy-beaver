"""Check for smaller shared parses of two fixed R273 emitter strings.

Compile with python-sat (CaDiCaL 1.9.5). Uses no external optimizer source.
The input lists the two streams and free phrases from the generator and
a candidate layout. Endpoints of a phrase occurrence are cut positions.
An occurrence may refer back to an earlier nonoverlapping, parsed interval.
Nested source intervals must be laminar. Each parse costs its internal cuts.
A solution is only a dictionary proposal, not a verified physical table.
"""
import sys
from pathlib import Path
from collections import defaultdict
from itertools import combinations
from pysat.solvers import Cadical195
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType

def get(path):
    return [tuple(map(int,t.split())) for t in Path(path).read_text().splitlines() if t.strip()]

def load(inp, sol):
    it=iter(get(inp))
    g,=next(it)
    def block():
        return [next(it) for _ in range(next(it)[0])]
    f=block()
    free=set(block())
    block()
    alph=[block() for i in range(g)]
    order,selection,*hint=get(sol)
    fst=f[0]+sum((alph[i][selection[i]] for i in order),())+f[1]
    return [fst,f[2]], free, set(hint)

words,free,hint=load(sys.argv[1],sys.argv[2])
cap,limit=map(int,sys.argv[3:5])
keep=int(sys.argv[5]) if len(sys.argv)>5 else 40
pool=IDPool()
var=pool.id
clauses=[]
def add(*xs):
    clauses.append(list(xs))
def imply(a,b):
    add(-a,b)
starts=[]
blocks=[]
cuts=[]
total=0
for w in words:
    blocks.append((total,total+len(w)))
    starts+=list(range(total,total+len(w)))
    cuts+=list(range(total+1,total+len(w)))
    total+=len(w)
w=words[0]+words[1]
places=defaultdict(list)
b=[var(('c',i)) for i in range(len(w)+1)]
for l,r in blocks:
    add(b[l]); add(b[r])
    for i in range(l,r):
        for j in range(i+1,min(r,i+max(keep,17))+1):
            places[w[i:j]].append(i)
# A reference always expands at an earlier occurrence. Pairwise disjoint
# source spans and nested spans are allowed. A source must contain a cut.
source={}
uses=defaultdict(list)
refs=defaultdict(list)
options=defaultdict(list)
incut=defaultdict(list)
def mark(x,a):
    length=len(x)
    u=(a,a+length)
    if u not in source:
        s=var(('src',u))
        source[u]=s
        imply(s,b[a])
        imply(s,b[a+length])
        add(-s,*b[a+1:a+length])
    return source[u]
for x,positions in places.items():
    length=len(x)
    if x in free:
        for i in positions:
            e=var(('lit',i,length))
            options[i].append((e,length))
    elif (len(positions)>1 and positions[-1]-positions[0]>=length
          and (length<=keep or x in hint)):
        seen=set()
        for i in positions:
            if i-positions[0]<length:
                continue
            e=var(('ref',i,length))
            options[i].append((e,length))
            choices=[]
            for a in positions:
                if a+length>i:
                    break
                s=mark(x,a)
                seen.add(s)
                choices.append(s)
                refs[s].append(e)
            add(-e,*choices)
        for p,q in combinations(sorted(seen),2):
            add(-p,-q)
for (a,z),s in source.items():
    add(-s,*refs[s])
    uses[w[a:z]].append(s)
for (a,z),s in source.items():
    for i in range(a+1,z):
        for j in range(z+1,min(len(w),i+max(17,keep))+1):
            t=source.get((i,j))
            if t:
                add(-s,-t)
for i in starts:
    add(-b[i],*(e for e,j in options[i]))
    for e,d in options[i]:
        imply(e,b[i])
        imply(e,b[i+d])
        incut[i+d].append(e)
        for k in range(i+1,i+d):
            imply(e,-b[k])
for i in cuts:
    add(-b[i],*incut[i])
# Shortest suffixes in the relaxation that ignores source alignment.
# The excess of each arc over the relaxed shortest path is nonnegative.
best=[0]*(len(w)+1)
for i in reversed(starts):
    best[i]=1+min(best[i+d] for _,d in options[i])
slack=max(136,cap)+len(words)-best[0]
print("lengths",list(map(len,words)),"budget",cap,"relaxed floor",best[0]-len(words),"target slack",cap+len(words)-best[0])
if slack<0:
    raise SystemExit("under floor")
# A list of ranks per position. Threshold k means that at least k units
# of slack have already been spent when the cut is reached.
rank=[[None]+[var(('rank',i,k)) for k in range(1,slack+1)] for i in range(len(w)+1)]
for i in starts:
    for k in range(2,slack+1):
        imply(rank[i][k],rank[i][k-1])
    for e,d in options[i]:
        j=i+d
        toll=1+best[j]-best[i]
        assert toll>=0
        if toll>slack:
            add(-e)
            continue
        if toll:
            imply(e,rank[j][toll])
            add(-e,-rank[i][slack+1-toll])
        for k in range(1,slack+1-toll):
            add(-e,-rank[i][k],rank[j][k+toll])
# The first occurrence of any bigram not covered by a free phrase
# must be split, since no reference could cover it.
for x,l in places.items():
    if len(x)==2 and not any(t[i:i+2]==x for t in free for i in range(len(t)-1)):
        add(b[l[0]+1])
print("CNF",pool.top,len(clauses),"possible source intervals",len(source),flush=True)
# Build an actual 136-cut witness by parsing the annealed dictionary,
# expanding each non-free phrase at first use. Test it as a positive
# control and use its phases for subsequent searches.
from functools import lru_cache
@lru_cache(None)
def parse(s):
    dp=[()] + [None]*len(s)
    for i in range(len(s)):
        for j in range(i+1,min(i+18,len(s))+1):
            x=s[i:j]
            if x!=s and (x in free or x in hint):
                p=dp[i]+(x,)
                if dp[j] is None or len(p)<len(dp[j]):
                    dp[j]=p
    return dp[-1]
selected=set()
spans={}
taken=set()
def expand(s,pos):
    selected.add(pos)
    if s in free:
        return
    if s in spans:
        taken.add(spans[s])
        return
    spans[s]=(pos,pos+len(s))
    for p in parse(s):
        expand(p,pos)
        pos+=len(p)
for s,(i,j) in zip(words,blocks):
    expand(s,i)
selected.add(len(w))
assert len(selected)-len(blocks)-1==136
hints=[source[key] for key in sorted(taken)]
hints += [val if i in selected else -val for i,val in enumerate(b)]
print("positive control",len(taken),"reused words,",len(selected)-3,"internal cuts")
def with_cap(bound):
    cs=list(clauses)
    room=bound+len(words)-best[0]
    if room<slack:
        # Block the first forbidden rank at each reached end point.
        cs.append([-rank[-1][room+1]])
    return cs
if not __debug__:
    raise RuntimeError("Assertions required")
with Cadical195(bootstrap_with=with_cap(136)) as solver:
    assert solver.solve(assumptions=hints)
    print("136-cut certificate accepted by CaDiCaL", flush=True)
targets=sorted(taken,key=lambda ab:-(ab[1]-ab[0]))
frozen=[source[key] for key in targets]
for pins in [len(frozen),24,16,8,0]:
    with Cadical195(bootstrap_with=with_cap(cap)) as solver:
        solver.set_phases(hints)
        solver.conf_budget(limit if pins==0 else max(5000,limit//5))
        ok=solver.solve_limited(assumptions=frozen[:pins])
        print("pinned",pins,"result",ok,solver.accum_stats(),flush=True)
        if ok:
            model=set(solver.get_model())
            picked=[w[i:j] for (i,j),s in source.items() if s in model]
            print("cuts",sum(b[i] in model for i in cuts),"phrases",len(picked))
            for x in sorted(picked,key=lambda x:(len(x),x)):
                print("phrase",*x)
            break
