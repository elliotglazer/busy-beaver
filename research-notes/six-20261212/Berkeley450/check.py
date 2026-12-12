"""Regenerate the 450 table in memory and compare its physical and logical decoder."""
from collections import Counter

from hashlib import sha256
from pathlib import Path
import json
from ready import check as startup, read

if not __debug__:
    raise RuntimeError("Keep assertions enabled.")
HERE = Path(__file__).resolve().parent
SRC = HERE / "zf-berkeley-451.tm"
DST = HERE / "machine.tm"
NEW_SHA = "4d4623ea8a3baf60d7fe518d550857bbe566250d71ba005a831e09764be149fa"
GRAPH_SHA = "3dddc0a2eb3edf363e26efb08e2ad8fe8e4840cdf861bb334be42185ca611dd4"
ISSUE = [28,81,63,47,64,78,59,77,58,25,82,65,49,62,46,31,23,14]
RET = [15,38,41]
ROOT = (7,1,0)
M = {q:q-int(q>445) for q in range(452) if q!=445}
donor, _ = read(SRC)
actual, digest = read(DST)
packed = (HERE / "decoder.hex").read_bytes()
assert sha256(packed).hexdigest() == GRAPH_SHA
G = int(packed, 16)

def table_check():
    assert len(donor)==902 and len(actual)==900 and digest==NEW_SHA
    lines = []
    for i,(w,r,t) in enumerate(donor):
        q,b = divmod(i,2)
        if q==445:
            continue
        if b==0 and q in (438,441):
            assert (w,r,t)==(0,True,87 if q==438 else 445)
            t=68
        assert actual[2*M[q]+b] == (w,r,M[t])
        lines.append(f'{M[q]} {b} {w} {"R" if r else "L"} {M[t]}\n')
    assert ''.join(lines).encode('ascii') == DST.read_bytes()
    assert [divmod(i,2) for i,v in enumerate(actual) if v[2]==450] == [(156,1)]
    todo=[0,*ISSUE,*RET]
    done=set(todo)
    for q in todo:
        if q==7 or q==451:
            continue
        assert q not in {438,441,445}
        for b in (0,1):
            t = donor[2*q+b][2]
            if t not in done:
                todo.append(t)
                done.add(t)
    return len(done)

def arm(cur,b,changed):
    q,p,e=cur
    v=(G>>(11*(8*q+4*e+2*p+b)))&2047
    assert 1<=v<=474
    if changed and not b and q in (438,441):
        assert v == (88 if q==438 else 446)
        v=69
    return (v-1,b,p) if v<=451 else v

def physical(cur,b,z,changed):
    """Check each physical arm using only e,p and b, in old state names."""
    q,p,e=cur
    t,ren=(actual,M) if changed else (donor,range(452))
    cells=[e,p,b]
    want=cells[:]
    if type(z)==tuple:
        assert z[1:] == (b,p)
        goal=(ren[z[0]],3)
    elif z in range(452,470):
        goal=(ren[ISSUE[z-452]],3)
    elif z==474:
        goal=(ren[451],3)
    elif z in range(470,473):
        assert b==1
        want[2]=0
        goal=(ren[RET[z-470]],1)
    else:
        assert z==473 and b==p==1
        want[1]=want[2]=0
        goal=(ren[41],0)
    x=2
    q=ren[q]
    for step in (1,2,3):
        assert 0<=x<=2, (cur,b,z,x,q)
        cells[x],r,q=t[2*q+cells[x]]
        x+=1 if r else -1
        if (q,x)==goal and cells==want:
            return step
    raise AssertionError((cur,b,z,q,x,goal,cells,want))

def leaves(changed):
    contexts=set()
    rounds=Counter()
    def visit(cur,w):
        if type(cur)==int:
            assert len(w)<=94 and '00000000' not in w
            yield w,cur
            return
        assert len(w)<94
        new = cur not in contexts
        contexts.add(cur)
        for b in (0,1):
            z=arm(cur,b,changed)
            if new:
                rounds[physical(cur,b,z,changed)]+=1
            yield from visit(z,w+str(b))
    leaf=list(visit(ROOT,''))
    stats=dict(contexts=len(contexts),arms=sum(rounds.values()),steps=dict(rounds),
               height=max(len(w) for w,_ in leaf),zeroRun=max(len(v) for w,_ in leaf for v in w.split('1')))
    return leaf,stats

def carry(w):
    """Carry from the last decoded bit. Overflow leaves a longer all-zero word."""
    j=w.rfind("0")
    if j<0:
        return "0"*(len(w)+1)
    return w[:j]+"1"+"0"*(len(w)-1-j)

def exits(w,op):
    """Every register test outcome, with the change in available address space."""
    if op<470:
        assert op>=452
        # Increment or positive decrement.
        k=carry(w)
        yield k,len(k)-len(w)+int(op>=461)
        if op>=461:
            # Zero decrement, erase through a zero then carry on the prefix.
            i=w.rfind("0")
            assert i>=0
            k=carry(w[:i])
            yield k,len(k)-i+1
    elif op==470:
        assert w[-1]=="1"
        i=w[:-1].rfind("0")
        assert i>=0
        k=carry(w[:i])
        yield k,len(k)-i
    elif op==471:
        assert w[-1]=="1"
        yield w[:-1],0
    elif op in (472,473):
        n=op-471
        assert w.endswith("1"*n)
        i=w[:-n].rfind("1")
        assert i>=0
        yield w[:i],0
    else:
        assert op==474

def flow(leaf):
    label={w.rstrip("0"):i for i,(w,_) in enumerate(leaf)}
    assert len(label)==len(leaf)
    def index(w):
        i=label[w.rstrip("0")]
        assert leaf[i][0].rstrip('0')==w.rstrip('0')
        return i
    def branch(w,op):
        for k,n in exits(w,op):
            assert len(k)<=95 and 0<=n<=2
            yield index(k),n
    ready=index('11110001011')
    return ready,[(op,tuple(branch(w,op))) for w,op in leaf]

def verify():
    runtime=table_check()
    old,oldstats=leaves(False)
    new,newstats=leaves(True)
    assert len(old)==len(new)==37819
    start,reference=flow(old)
    assert (start,reference)==flow(new)
    scans=startup(DST,startup(SRC))
    return dict(sha256=digest,states=450,transitions=900,old=oldstats,new=newstats,
                changedLeafAddresses=sum(a!=b for a,b in zip(old,new)),leaves=len(new),
                successorCases=sum(len(arcs) for op,arcs in reference),readyLeaf=start,
                runtimeClosureSize=runtime,dispatcherVisits=len(scans),readyStep=scans[-1][3])

if __name__=='__main__':
    print(json.dumps(verify(),sort_keys=True,indent=2))
