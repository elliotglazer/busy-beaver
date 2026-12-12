"""Independent proof-record verifier. Only Python standard library is needed.

Given a literal formula word and a DAG, replay all symbolic steps. Flat
implication entailments use truth tables on opaque atoms, not the builder's
BDD. Certified metarules have to be derived first on formal placeholders.
"""
import json
from pathlib import Path
from functools import lru_cache
import sys

if not __debug__:
    raise RuntimeError("Run without -O")
HEAD="HDCiRXADCXDCDACHACCCADCiHCHCACiDCiHDCiACiDCiHACCACC"

def gate_expr(word):
    assert word.startswith(HEAD) and word.endswith('GF')
    stack=[]
    for op in word[len(HEAD):-2]:
        if op in 'AHD':stack.append(op)
        elif op=='C':
            a,b=stack[-2:]
            stack[-2:]=[('I',a,b)]
        else:
            assert op=='i'
            tag,a,b=stack.pop()
            stack.append(({'I':'Q','Q':'M'}[tag],b,a))
    g,=stack
    return g

def verify(r):
    g=gate_expr(r['word'])
    ts=[tuple(x)for x in r['terms']]
    assert ts[:3]==[(0,),(1,),(2,)]
    def index(a,bound=len(ts)):
        return type(a) is int and 0<=a<bound
    ns={}
    fv=[]
    for k,n in enumerate(ts):
        assert n not in ns
        ns[n]=k
        if k<3:
            assert type(n[0]) is int
            fv.append(0)
        elif n[0]=='var':
            assert len(n)==2 and index(n[1],3)
            fv.append(1<<n[1])
        else:
            tag,a,b=n
            assert tag in ('I','Q','M') and index(a,k) and index(b,k)
            fv.append(fv[a]|fv[b])
    def I(a,b):return ns['I',a,b]
    def Q(a,b):return ns['Q',a,b]
    def M(a,b):return ns['M',a,b]
    def recur(fn,vals):
        if isinstance(fn,str):return vals[fn]
        tag,a,b=fn
        return ns[tag,recur(a,vals),recur(b,vals)]
    F=Q(0,1)
    def N(a):return I(a,F)
    def O(a,b):return I(I(a,b),b)
    def C(a,b):return N(I(a,N(b)))
    def E(a,b):return C(I(a,b),I(b,a))
    def Di(a,b):return N(Q(a,N(b)))
    def R(a):return O(F,a)

    # Every column is a word of 2^n bits. The jth variable alternates
    # between zero and one on blocks of length 2^j.
    @lru_cache(None)
    def atoms(a):
        n=ts[a]
        if n[0]=='I':return atoms(n[1])|atoms(n[2])
        return frozenset((a,))
    @lru_cache(None)
    def columns(n):
        assert n<=18
        mask=(1<<(1<<n))-1
        return mask,[mask//((1<<(1<<j))+1)for j in range(n)]
    max_atoms=0
    def test(inputs,out):
        nonlocal max_atoms
        ats=frozenset().union(*(atoms(v)for v in [out,*inputs]))
        max_atoms=max(max_atoms,len(ats))
        mask,cols=columns(len(ats))
        env=dict(zip(ats,cols))
        def val(n):
            if n not in env:
                t,a,b=ts[n]
                assert t=='I'
                env[n]=(val(a)^mask)|val(b)
            return env[n]
        m=mask
        for p in inputs:m&=val(p)
        return m&val(out)==m
    def subst(n,args):
        if n<3:return n
        h=ts[n]
        if h[0]=='var':return args[h[1]]
        return ns[h[0],subst(h[1],args),subst(h[2],args)]

    # Each record r has a set of formal hypotheses and a flag for
    # dependence on a guarded gate. A reusable schema may have no gate in
    # its ancestry since c≠h need not survive arbitrary substitution.
    done={}
    used=set()
    for name,(arity,prems,last) in r['templates'].items():
        assert type(name) is str and index(arity,4)
        assert all(index(x) and fv[x]<(1<<arity) for x in (*prems,last))
    for idx,(f,step) in enumerate(r['steps']):
        tag,*args=step
        assert index(f) and f not in done
        assert all(index(x) for x in (args[1:] if tag=='D' else args))
        deps=[]
        if tag=='hyp':
            assert not args
            done[f]=(frozenset((f,)),False)
            continue
        elif tag=='zero':
            assert f==0 and not args
        elif tag=='GEN':
            i,x=args
            assert f==Q(i,x)
            deps=[x]
        elif tag=='P':
            assert test(args,f),('implication',idx)
            deps=args
        elif tag=='B':
            c,d,h=args
            first=Q(d,Q(c,O(Q(d,c),h)))
            second=I(Q(d,Q(c,Q(d,h))),I(h,c))
            assert f==I(first,I(second,c))
        elif tag=='G':
            c,d,h=args
            assert c!=h and 0<=c<len(ts) and 0<=h<len(ts)
            assert not (fv[c]|fv[h]|fv[d])
            assert f==recur(g,dict(A=c,H=h,D=d))
        elif tag=='D':
            name,*params=args
            n,prems,last=r['templates'][name]
            assert len(params)==n and all(not fv[t] for t in params)
            hyps,guarded=done[last]
            assert not guarded and hyps<=set(prems)
            assert f==subst(last,params)
            deps=[subst(p,params) for p in prems]
            used.add(name)
        else:
            raise ValueError(tag)
        assert all(p in done for p in deps)
        done[f]=(frozenset().union(*(done[p][0] for p in deps)),
                 tag in ('G','D') or any(done[p][1]for p in deps))
    for name,(arity,prems,last) in r['templates'].items():
        hyps,guarded=done[last]
        assert not guarded and hyps<=set(prems)

    # Check exact encoded conclusions, with separate control per name.
    names=r['names']
    v,u,x,y,o,t=names
    assert len(set(names))==len(names)
    assert all(index(a) and not fv[a] for a in names)
    basic={}
    for a in names:
        tag,m,f=ts[a]
        assert tag=='I' and f==F
        tag,b,z=ts[m]
        assert tag=='M' and z==0
        tag,n,f=ts[b]
        assert tag=='I' and f==F
        assert ts[n][0]=='Q' and ts[n][2]==0
        basic[a]=b
    assert len(set(basic.values()))==len(names)
    def hit(a,q):return N(Q(basic[q],I(q,M(a,q))))
    def same(a,b):return Q(v,E(hit(a,v),hit(b,v)))
    def rep(a):
        p=hit(v,u)
        return C(Di(u,p),Q(u,I(p,same(u,a))))
    def mem(a,b):return Di(v,C(rep(a),hit(b,v)))
    rows=Q(t,E(mem(t,o),O(mem(t,x),same(t,y))))
    targets={
        'refl':same(x,x),
        'symmetry':I(same(x,y),same(y,x)),
        'transitivity':I(same(x,y),I(same(y,t),same(x,t))),
        'member_arg1':I(same(x,y),I(mem(x,t),mem(y,t))),
        'member_arg2':I(same(x,y),I(mem(t,x),mem(t,y))),
        'unique':I(rep(x),I(rep(y),same(x,y))),
        'copy':Di(y,same(x,y)),
        'rep':Di(v,rep(y)),
        'null':Di(x,Q(t,N(mem(t,x)))),
        'adjunction':Q(x,Q(y,Di(o,rows))),
        'nested_UI':I(Q(x,Q(y,mem(x,y))),Q(y,mem(t,y))),
    }
    assert r['goals']=={k:R(a) for k,a in targets.items()}
    for name,goal in r['goals'].items():
        assert index(goal) and not fv[goal] and not done[goal][0],('open goal',name)
    return {'status':'PASS','goals':len(targets),'steps':len(done),'nodes':len(ts),
            'templates':len(used),'max_truth_table_atoms':max_atoms}

if __name__=='__main__':
    r=json.loads(Path(sys.argv[1]).read_text())
    if len(sys.argv)>2:
        assert r['word']==Path(sys.argv[2]).read_text().strip()
    print(verify(r))
