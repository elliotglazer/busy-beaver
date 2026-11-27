"""Complete unary-function PA calculus using PA196's MP, rho8, and cache generalization."""
from collections import Counter
from functools import cache
import hashlib
import json
import random
from pathlib import Path
from horn_source import e,layout
from descent_price import sp

HERE=Path(__file__).resolve().parent
def I(x,y):return ('I',x,y)
def C(f,g):return ('C',f,g)
def J(x,y):return ('J',x,y)
def Aux(x,y):return ('Aux',x,y)
def G(x,y):return Aux(J(x,y),'F')
def d(x):return Aux(x,'T')
def at(p,t):return C(p,J(t,'id'))
def eq(x,y):return C('eq',J(x,y))
def suc(t):return C('succ',t)
def add(x,y):return C('add',J(x,y))
def mul(x,y):return C('mul',J(x,y))
def lift(t):return J('fst',C(t,'snd'))
def schemas():
    a,b,c='a','b','c'
    z='F'
    r={
        'explosion':I(z,a),
        'global_euclidean':I(G(a,b),I(G(a,c),G(c,b))),
        'global_transport':I(G(a,b),I(a,b)),
        'composition_left':I(G(a,b),G(C(a,c),C(b,c))),
        'composition_right':I(G(a,b),G(C(c,a),C(c,b))),
        'pair_left':I(G(a,b),G(J(a,c),J(b,c))),
        'pair_right':I(G(a,b),G(J(c,a),J(c,b))),
        'd_congruence':I(G(a,b),G(d(a),d(b))),
        'id_left':G(C('id',a),a),
        'id_right':G(C(a,'id'),a),
        'associate':G(C(C(a,b),c),C(a,C(b,c))),
        'first':G(C('fst',J(a,b)),a),
        'second':G(C('snd',J(a,b)),b),
        'paired_composition':G(C(J(a,b),c),J(C(a,c),C(b,c))),
        'imp_as_arithmetic':G(I(a,b),C('impl',J(a,b))),
        'zero_composition':G(C(z,a),z),
        'd_naturality':G(C(d(a),b),d(C(a,lift(b)))),
        'equality_substitution':I(eq(a,b),I(at(c,a),at(c,b))),
        'succ_nonzero':I(eq(suc(a),z),z),
        'succ_injective':I(eq(suc(a),suc(b)),eq(a,b)),
        'add_zero':eq(add(a,z),a),
        'add_succ':eq(add(a,suc(b)),suc(add(a,b))),
        'mul_zero':eq(mul(a,z),z),
        'mul_succ':eq(mul(a,suc(b)),add(mul(a,b),a)),
        'descent':I(at(a,z), I(I(at(a,d(a)),at(a,suc(d(a)))),at(a,b))),
    }
    return r

def word(t):
    return [t] if isinstance(t,str) else word(t[1])+word(t[2])+[t[0]]

def macros(basis):
    mc={'a':e.mac['a'],'b':e.mac['b'],'c':e.mac['c'],'I':e.mac['I'],'C':e.mac['Q'],
        'J':e.mac['E'],'Aux':e.mac['R'],'T':e.mac['Z'],'F':e.mac['F']}
    freq=Counter(v for row in basis.values() for v in word(row) if v not in mc)
    nums=[9,17,21,29,33,37,49,53]
    assert len(nums)==len(freq)
    codes=dict(zip(sorted(freq,key=lambda v:(-freq[v],v)),nums))
    for name,n in codes.items():
        # A short shared binary increment tree bounds the source depth.
        chunks=[sp.serial([('CI',1)]*min(5,n-i)) for i in range(0,n,5)]
        mc[name]=sp.serial([e.mac['Z']]+chunks)
    return mc,codes

def main():
    basis=schemas()
    words={name:word(t) for name,t in basis.items()}
    mc,codes=macros(basis)
    rng=random.Random(191601)
    best=None
    for i in range(40):
        t,order=layout(words.values(),mc,rng)
        score=(len(sp.nodes(t)),sp.metrics(t)['maximum_depth'])
        if best is None or score<best[0]:best=score,t,order,i
    _,emit,order,i=best
    assert sp.boundary(emit)==(0,0,False)
    new=sp.apply_closed_splices(e.tree,{(503,2258):emit,(2258,3658):e.mac['Z']})
    sites=e.s.sites(new)
    raw=e.s.compact(sites)
    (HERE/'cartesian.sites.json').write_bytes(raw)
    out=dict(count=len(basis),extra_retained='restricted rho8 + closed right composition and modus ponens',
             codes=codes,schemas=basis,trial=i,layout_trials=40,seed=191601,
             order=[next(k for k,w in words.items() if w==v) for v in order],
             emit=sp.metrics(emit),whole=sp.metrics(new),sha256=hashlib.sha256(raw).hexdigest())
    (HERE/'cartesian.json').write_text(json.dumps(out,indent=2)+'\n')
    print(out['count'],out['codes'],out['emit'],out['whole'],out['sha256'])

if __name__=='__main__':main()
