"""Independently extract both decoder trees, without graph hints or tables."""
from pathlib import Path
from hashlib import sha256
from collections import Counter
import sys

if not __debug__: raise RuntimeError("Enable assertions")
P=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).resolve().parent.parent/'generic'/'berkeley450'
inc=[28,81,63,47,64,78,59,77,58]
dec=[25,82,65,49,62,46,31,23,14]
ret=[15,38,41]

def read(name,n):
    data=(P/name).read_bytes()
    if n==451: assert sha256(data).hexdigest()=='034c26fb655f32123c516bfab93be38d5e055415058eb29e856c4c9a80e74d64'
    rows={}
    for line in data.decode('ascii').splitlines():
        if line=='#! start 0':
            assert not rows
            continue
        q,b,w,m,t=line.split()
        assert (int(q),int(b))==divmod(len(rows),2)
        assert m in ('L','R') and w in ('0','1') and 0<=int(t)<=n
        rows[int(q),int(b)]=(int(w),1 if m=='R' else -1,int(t))
    assert len(rows)==2*n and [x for x in rows if rows[x][2]==n]==[(156,1)]
    return rows

def check(T,n):
    # Derive all possible arms from the literal table with a three-cell tape.
    cache={}
    phases=Counter()
    def branch(q,x,y,b):
        key=q,x,y,b
        if key in cache: return cache[key]
        tape={0:b,-1:x,-2:y}
        pos=0
        for length in (1,2,3):
            assert pos in tape
            w,m,q=T[q,tape[pos]]
            tape[pos]=w
            pos+=m
            if pos==1:
                assert tape=={0:b,-1:x,-2:y}
                if q==n:r='H'
                elif q in inc:r='I'+str(inc.index(q))
                elif q in dec:r='D'+str(dec.index(q))
                else:r=q
                break
            if pos==-1 and b==1 and q in ret and tape=={0:0,-1:x,-2:y}:
                r={15:'B',38:'R1',41:'R2'}[q]
                break
            if pos==-2 and b==x==1 and q==41 and tape=={0:0,-1:0,-2:y}:
                r='R3'
                break
        else:raise ValueError(key)
        phases[length]+=1
        cache[key]=r
        return r

    todo=[0,*inc,*dec,*ret]; seen=set(todo)
    for q in todo:
        assert q not in {438,441,445}
        for b in (0,1):
            s=T[q,b][2]
            if s not in seen|{7,n}:
                seen.add(s)
                todo.append(s)
    words=[]
    def visit(q,word,x,y):
        assert len(word)<=94 and '00000000' not in word
        if isinstance(q,str):
            if q.startswith('D') or q=='B':assert '0' in word
            if q=='B' or q.startswith('R'):assert word[-1]=='1'
            if q.startswith('R'):assert word.count('1')>=int(q[1])
            if q=='R3':assert word.endswith('11')
            words.append((word,q))
        else:
            for b in (0,1):visit(branch(q,x,y,b),word+str(b),b,x)
    visit(7,'',1,0)

    # First/last leaf of each enclosing subtree implements the structured rules.
    starts={};ends={}
    for i,(w,_) in enumerate(words):
        for k in range(len(w)+1):
            prefix=w[:k]
            starts.setdefault(prefix,i)
            ends[prefix]=i+1
    edges=[]
    N=len(words)
    for i,(w,op) in enumerate(words):
        if op.startswith('R'):
            path=w.rsplit('1',int(op[1]))[0]
            edges.append((op,(starts[path],0)))
        elif op=='H': edges.append((op,))
        elif op.startswith('D') or op=='B':
            target=ends[w.rsplit('0',1)[0]]
            delta=int(op.startswith('D'))
            skip=(target%N,delta+int(target==N))
            edges.append((op,((i+1)%N,delta+int(i+1==N)),skip) if delta else (op,skip))
        else:edges.append((op,((i+1)%N,int(i+1==N))))
    start=starts['11110001011']
    print('states',n,'contexts',len(cache)//2,'contractions',dict(phases),'runtime',len(todo),'start',start,'leaves',len(words),'max word',max(len(w) for w,_ in words))
    return start,edges,words

old=read('zf-berkeley-451.tm',451)
new=read('machine.tm',450)
def renumber(q):
    assert q!=445
    return q-int(q>445)
for q,b in old:
    if q==445: continue
    w,d,t=old[q,b]
    if q in (438,441) and b==0:w,d,t=0,1,68
    assert new[renumber(q),b]==(w,d,renumber(t))
a,b,c=check(old,451)
x,y,z=check(new,450)
assert (a,b)==(x,y)
diff=[i for i in range(len(c)) if c[i]!=z[i]]
print('differing addresses',len(diff),'first',diff[0],'last',diff[-1])
print('entry',c[a],z[x],'successors',sum(len(edge)-1 for edge in b))

# Direct physical spot checks for all changed words and each branch.
def sample(T,words,edges):
    def frame(path,slot,registers):
        fixed=[0]*132+[1]+[0]*59
        rt=path.ljust(slot,'0')+''.join('1'*(i+1)+'0' for i in fixed+registers[::-1])
        return 1,int(rt[::-1],2)
    def tick(l,r,q):
        w,d,q=T[q,r&1]
        if d==1:return 2*l+w,r>>1,q
        return l>>1,4*(r>>1)+2*w+(l&1),q
    def advance(l,r,path,n):
        q=7
        for ticks in range(1,200000):
            l,r,q=tick(l,r,q)
            if q==7:
                n-=1
                if not n:return l,r,ticks
                assert l==1 and r%(2**len(path))==int(path[::-1],2)
        raise AssertionError(path)
    def step(i,slot,reg):
        path,op=words[i]
        live=reg.copy()
        arc=1
        visits=1
        if op[0] in 'ID':
            j=int(op[1])
            visits+=j+1
            if op[0]=='I':live[j]+=1
            elif live[j]>0:live[j]-=1
            else:arc+=1
        after,delta=edges[i][arc]
        l,r,ticks=advance(*frame(path,slot,reg),path,visits)
        assert (l,r)==frame(words[after][0],slot+delta,live),(i,op,path,reg)
        return after,slot+delta,live,visits,ticks
    l=r=q=0
    for _ in range(39753):l,r,q=tick(l,r,q)
    assert q==7 and (l,r)==frame('',19,[0]*9)
    i=0
    slot=19
    reg=[0]*9
    dispatches,ticks=1,39753
    for _ in range(126):
        i,slot,reg,k,t=step(i,slot,reg)
        dispatches+=k
        ticks+=t
    assert (i,slot,reg,dispatches,ticks)==(37736,107,[3,0,0,0,1,0,0,0,0],774,755805)
    total=0
    for i in diff:
        for reg in ([0]*9,[1,2,3,4,5,6,7,8,9]):
            step(i,107,reg)
            total+=1
    print(len(T)//2,'bootstrap checks',dispatches,ticks,'sampled register instructions',total)
sample(old,c,b)
sample(new,z,y)
