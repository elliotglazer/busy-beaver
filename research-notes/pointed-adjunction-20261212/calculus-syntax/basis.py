"""Recover positive classical implication from ordered O and zero.

The 34 detachment incidences are the Lukasiewicz proof discussed in
Wernhard and Bibel, Investigations into Proof Structures (2023), Fig. 12,
https://arxiv.org/pdf/2304.12827#page=48 . Use axiom zero wherever the
standard condensed proof discharges a fresh letter, as in the PA141
positive suppliers. Fresh arithmetic instances must be chosen first.
This program unifies the entire tree with the target, freezes the labels,
then checks every single raw instance for the order constraint.
"""
from functools import lru_cache
from itertools import count

if not __debug__:
    raise RuntimeError("Run without -O")

# 0 is the numeral zero, 1 is an instance of O, all others MP.
D=[None,None,(1,1),(1,2),(3,1),(4,0),(1,5),(1,6),(1,7),(8,1),
   (9,0),(10,1),(1,11),(1,12),(1,13),(1,14),(15,1),(16,0),
   (17,1),(18,11),(19,1),(1,20),(21,21),(22,0),(17,23),(24,18),
   (6,5),(26,0),(24,27),(10,28),(18,29),(30,30),(25,31),
   (32,25),(30,27),(10,10)]
# 27 is I, 29 evaluation, 33 transitivity B, 34 Peirce, 35 weakening K.
# Derive exchange C, reversed transitivity, contraction W and sharing S.
def comp(f,g):
    return ((33,f),g)
swap=comp(33,(33,29))
rev=(swap,33)
contract=comp((33,34),34)
share=comp((rev,rev),comp(swap,(rev,contract)))
p,q,r='p','q','r'
goals={
    'K':(35,(p,(q,p))),
    'Peirce':(34,(((p,q),p),p)),
    'identity':(27,(p,p)),
    'eval':(29,(p,((p,q),q))),
    'B':(33,((p,q),((q,r),(p,r)))),
    'C':(swap,((p,(q,r)),(q,(p,r)))),
    'B_rev':(rev,((q,r),((p,q),(p,r)))),
    'W':(contract,((p,(p,q)),(p,q))),
    'S':(share,((p,(q,r)),((p,q),(p,r)))),
}

def derivation(tree,goal):
    # Negative integers denote flexible variables, 0,p,q,r are rigid.
    # A pair denotes implication.
    stream=count(-1,-1)
    env={}
    rows=[]
    fresh=lambda:next(stream)
    def deref(a):
        while isinstance(a,int) and a in env:a=env[a]
        return a
    def occurs(v,u):
        u=deref(u)
        return v==u or (isinstance(u,tuple) and any(occurs(v,x) for x in u))
    def unify(a,b):
        a,b=deref(a),deref(b)
        if a==b:return
        if isinstance(a,int) and a<0:
            assert not occurs(a,b)
            env[a]=b
        elif isinstance(b,int) and b<0:unify(b,a)
        else:
            assert isinstance(a,tuple) and isinstance(b,tuple),(a,b)
            unify(a[0],b[0]);unify(a[1],b[1])
    def instantiate(t):
        if t==0:
            out=0
            desc=('zero',)
        elif t==1:
            c,j,d,h=(fresh() for _ in range(4))
            out=(((c,j),d),((d,c),(h,c)))
            desc=('O',c,j,d,h)
        else:
            left,right=D[t] if isinstance(t,int) else t
            a,b=instantiate(left),instantiate(right)
            out=fresh()
            unify(rows[a][0],(rows[b][0],out))
            desc=('MP',a,b)
        rows.append((out,desc))
        return len(rows)-1
    root=instantiate(tree)
    unify(rows[root][0],goal)
    @lru_cache(None)
    def ground(t):
        t=deref(t)
        if isinstance(t,tuple):return ground(t[0]),ground(t[1])
        return 0 if isinstance(t,int) else t
    return [(ground(f),tuple([d[0],*map(ground,d[1:])]) if d[0]=='O' else d) for f,d in rows]

def structural_bound(a,b):
    return a==0 or a==b or (isinstance(b,tuple) and any(structural_bound(a,k) for k in b))

def check(lines,goal):
    checks=0
    for i,(f,d) in enumerate(lines):
        if d[0]=='zero':assert f==0
        elif d[0]=='O':
            _,a,b,c,h=d
            assert f==(((a,b),c),((c,a),(h,a)))
            assert structural_bound(b,c),(i,b,c)
            checks+=1
        else:
            op,a,b=d
            assert op=='MP' and 0<=a<i and 0<=b<i
            assert lines[a][0]==(lines[b][0],f)
    assert lines[-1][0]==goal
    return checks

def report():
    results={}
    for name,(tree,goal) in goals.items():
        lines=derivation(tree,goal)
        leaves=check(lines,goal)
        results[name]={'lines':len(lines),'checks':leaves}
    return results

if __name__=='__main__':
    for name,result in report().items():
        print(name,result)
