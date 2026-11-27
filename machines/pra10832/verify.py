"""Semantic controls for the finite clauses, compiled stack code, and physical kernel."""
import hashlib, json
from pathlib import Path
from collections import deque
import rules as r
import stack_program as sp
import build

def bits(x):
    if isinstance(x,r.Pair): return [1]+bits(x.l)+bits(x.r)
    assert x==0
    return [0]
def subst(tree,env):
    if isinstance(tree,str): return env[tree]
    if isinstance(tree,r.Pair): return r.P(subst(tree.l,env),subst(tree.r,env))
    return tree
def tick(nodes,pc,S):
    op,*xs=nodes[pc]
    if op=='push':
        s,b,n=xs; S[s].append(b); return n
    if op=='pop':
        s,e,z,o=xs
        if not S[s]: return e
        return (z,o)[S[s].pop()]
    raise AssertionError('unexpected HALT')

def check_clauses():
    num,nodes,start,step,cmds=sp.make()
    env={v:r.P(r.atom(i%5),r.atom((i+1)%7)) for i,v in enumerate('abcdefghijklmnopqrstuvwxyz')}
    traces=0
    for ix,(name,h,ps) in enumerate(r.rules):
        vs=r.variables(h,*ps)
        for corrupt in ([False,True] if ps else [False]):
            S=[[] for _ in range(num)]
            for v in reversed(vs): S[2].extend(reversed(bits(env[v])))
            for pre in reversed(ps): S[3].extend(reversed(bits(subst(pre,env))))
            if corrupt: S[3][-1]^=1
            pc=cmds[3+ix]
            while pc!=step and pc!=start:
                pc=tick(nodes,pc,S);traces+=1
            if corrupt: assert pc==start,name
            else:
                assert pc==step and S[3]==bits(subst(h,env))[::-1],name
                assert all(not s for i,s in enumerate(S) if i!=3),name
    return traces

def machine(rows,limit):
    ones=set(); q=x=0
    for i in range(limit):
        w,d,q=rows[q][int(x in ones)]
        if w: ones.add(x)
        else: ones.discard(x)
        x+=d
        if q<0: return i+1,x,ones
    raise AssertionError('timeout')

def check_physical():
    examples=0
    for addr in range(6):
        for pattern in [(),(0,),(1,),(1,0,1),(0,1,1,0),(1,)*8]:
            for pops in [0,1,len(pattern),len(pattern)+2]:
                ns=[('halt',)]
                def add(row): ns.append(row);return len(ns)-1
                trap=len(ns);ns.append(('push',0,0,trap))
                nxt=0
                for off in reversed(range(pops)):
                    idx=len(pattern)-1-off
                    routes=[trap]*3;routes[0 if idx<0 else 1+pattern[idx]]=nxt
                    nxt=add(('pop',addr,*routes))
                for b in reversed(pattern): nxt=add(('push',addr,b,nxt))
                # Keep unrelated stack data across all operations.
                fixed=(addr+1)%6
                for b in [0,1,1]: nxt=add(('push',fixed,b,nxt))
                rows=build.physical(6,ns,nxt)
                _,x,ones=machine(rows,10000)
                expected={0}
                for col,bb in [(addr,pattern[:max(0,len(pattern)-pops)]),(fixed,[1,1,0])]:
                    for j,b in enumerate(bb):
                        pos=13*j+1+2*col
                        expected.add(pos)
                        if b: expected.add(pos+1)
                assert x==1 and ones==expected,(addr,pattern,pops)
                examples+=1
    return examples

def read(path):
    rs=[]
    with path.open('rt',encoding='ascii') as f:
        for n,line in enumerate(f):
            s,b,w,d,t=line.split()
            assert (int(s),int(b))==divmod(n,2)
            if n%2==0: rs.append([])
            rs[-1].append((int(w),1 if d=='R' else -1,int(t)))
    N=len(rs)
    assert all(0<=t<=N and w in (0,1) for pair in rs for w,d,t in pair)
    return [[(w,d,-1 if t==N else t) for w,d,t in pair] for pair in rs]
def conj(a,b):
    todo=[0];dest={0:0}
    for i in todo:
        j=dest[i]
        for (w,d,x),(v,e,y) in zip(a[i],b[j]):
            assert (w,d)==(v,e)
            assert (x<0)==(y<0)
            if x<0: continue
            if x in dest: assert dest[x]==y
            else: dest[x]=y;todo.append(x)
    assert len(dest)==len(a) and len(set(dest.values()))==len(b)
    return len(dest)
def main():
    here=Path(__file__).resolve().parent
    out={'clause_successes':len(r.rules),'bad_premise_rejections':sum(bool(ps) for _,h,ps in r.rules),
         'stack_transitions_in_controls':check_clauses(),'physical_stack_examples':check_physical()}
    a=read(here/'ordinary-baseline.tm');b=read(here/'ordinary-reduced.tm')
    out['literal_homomorphism_states']=conj(a,b)
    w,d,j=b[0][0];b[0][0]=(1-w,d,j)
    try: conj(a,b)
    except AssertionError: out['changed_write_rejected']=True
    else: raise AssertionError('mutation passed')
    (here/'checks.json').write_bytes((json.dumps(out,indent=2)+'\n').encode())
    print(json.dumps(out,indent=2))
if __name__=='__main__': main()
