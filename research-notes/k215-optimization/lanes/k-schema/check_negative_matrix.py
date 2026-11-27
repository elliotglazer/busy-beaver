"""Bounded semantic check of K negative-matrix schema, including shadowed roles.
This is a finite implementation check, not an unbounded theorem proof.
"""
from collections import Counter
from itertools import product
import json
from pathlib import Path
F = ('F',)
P = ('P',)
def I(x,y): return ('I',x,y)
def N(x): return I(x,F)
def A(v,x): return ('A',v,x)
def M(x,y): return ('M',x,y)
def old_req(b,k,m): return A(b,I(m,N(A(b,I(m,N(M(b,k)))))))
def new_req(b,k,m): return I(A(b,I(M(b,k),m)),A(b,m))
def clos(a,b,k,m,req,negative):
    sub = A(k,I(M(k,a),M(k,b)))
    inner = A(a,I(sub,req(b,k,m)))
    core = I(inner,m) if negative else I(m,N(inner))
    return A(b,I(M(b,k),N(A(a,core))))
def bundle(a,b,c,m,negative):
    req = new_req if negative else old_req
    nk = A(c,I(clos(a,b,c,m,req,negative),N(req(b,c,m))))
    rv = I(M(a,b),A(c,M(a,b)))
    return N(I(rv,nk))
def ev(t,env,mem,pmat):
    op=t[0]
    if op=='F': return False
    if op=='P': return pmat[2*env[0]+env[1]]
    if op=='M': return mem[2*env[t[1]]+env[t[2]]]
    if op=='I': return not ev(t[1],env,mem,pmat) or ev(t[2],env,mem,pmat)
    if op=='A':
        for d in range(2):
            e=list(env); e[t[1]]=d
            if not ev(t[2],e,mem,pmat): return False
        return True
    raise ValueError(op)
def count(t):
    n=Counter({t[0]:1})
    if t[0]=='I': n += count(t[1])+count(t[2])
    elif t[0]=='A': n += count(t[2])
    return n
checks=0
for a,b in product(range(2), repeat=2):
    old = bundle(a,b,2,N(P),False)
    new = bundle(a,b,2,P,True)
    for offdiag in product((False,True),repeat=2):
        mem=(False,offdiag[0],offdiag[1],False)
        for pmat in product((False,True),repeat=4):
            for env in product(range(2),repeat=3):
                assert ev(old,env,mem,pmat)==ev(new,env,mem,pmat), (a,b,mem,pmat,env)
                checks+=1
result={'scope':'Two-element implementation check; includes a=b; not a proof of all structures',
        'checks':checks,'pass':True,
        'old_expanded_bundle_counts':dict(count(bundle(0,1,2,P,False))),
        'negative_expanded_bundle_counts':dict(count(bundle(0,1,2,P,True)))}
Path(__file__).with_suffix('.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result))
zero_checks=0
for a,b in ((0,1),(1,0)):
    nk=A(0,I(clos(a,b,0,P,new_req,True),N(new_req(b,0,P))))
    positive=N(nk)
    for offdiag in product((False,True),repeat=2):
        mem=(False,offdiag[0],offdiag[1],False)
        expected=any(not any(mem[2*x+y] for x in range(2)) for y in range(2)) if (a,b)==(0,1) else True
        for env in product(range(2),repeat=3):
            assert ev(positive,env,mem,(True,True,True,True))==expected
            zero_checks+=1
result['fixed_role_zero_cases']=zero_checks
result['fixed_role_zero_pass']=True
Path(__file__).with_suffix('.json').write_text(json.dumps(result,indent=2)+'\n')
print('fixed-role zero cases:',zero_checks,'PASS')
