"""Compile the full typed descent checker to ground Horn rows and register sites."""
from collections import Counter
from pathlib import Path
import hashlib
import json
import random
import sys
from descent_price import descent_basis,required_macros,sp
from layout_descent import Grammar

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))
from return_pop_probe import e

def op(f,*args):
    for a in args:
        f=('@',f,a)
    return f

def atom(name,*args):
    payload=args[-1]
    for a in reversed(args[:-1]):
        payload=('@',a,payload)
    return ('fact',name,payload)

def horn(*formulas):
    t=formulas[-1]
    for a in reversed(formulas[:-1]):
        t=('if',a,t)
    return t

def word(t):
    if isinstance(t,str):
        return [t]
    return word(t[1])+word(t[2])+[t[0]]

def rows(object_basis=None):
    a,b,c='a','b','c'
    n,o='nat','prop'
    arr=lambda x,y:op('arrow',x,y)
    ty=lambda x,t:atom('typed',x,t)
    eq=lambda x,y:atom('equiv',x,y)
    th=lambda x:atom('proved',x)
    ax=lambda x:atom('axiom',x)
    expect=lambda key,t:atom('expects',key,t)
    use=lambda key,t:atom('applied',key,t)
    object_basis=descent_basis() if object_basis is None else object_basis
    out={f'object_{k}':ax(t) for k,t in object_basis.items()}
    out.update(
        admit=horn(ax(a),ty(a,o),th(a)),
        detach=horn(th(a),th(op('imp',a,b)),th(b)),
        convert=horn(th(a),eq(a,b),ty(b,o),th(b)),
        type_K=ty('K',arr(a,arr(b,a))),
        type_S=ty('S',arr(arr(a,arr(b,c)),arr(arr(a,b),arr(a,c)))),
        type_prepare=horn(ty(a,arr(b,c)),expect(op(a,b),c)),
        type_use=horn(ty(b,c),use(op(a,c),op(a,b))),
        type_apply=horn(expect(a,b),use(a,c),ty(c,b)),
        equality_euclidean=horn(eq(a,b),eq(a,c),eq(c,b)),
        equality_left=horn(eq(a,b),eq(op(a,c),op(b,c))),
        equality_right=horn(eq(a,b),eq(op(c,a),op(c,b))),
        reduce_K=eq(op('K',a,b),a),
        reduce_S=eq(op('S',a,b,c),op(op(a,c),op(b,c))),
    )
    signatures={'false':o,'imp':arr(o,arr(o,o)),'zero':n,'succ':arr(n,n),
                'eq':arr(n,arr(n,o)),'add':arr(n,arr(n,n)),
                'mul':arr(n,arr(n,n)),'mu':arr(arr(n,o),n)}
    out.update({f'type_{name}':ty(name,t) for name,t in signatures.items()})
    return out

def make_macros(rows):
    base,_=required_macros()
    vocabulary=Counter(x for t in rows.values() for x in word(t))
    meta_heads=['proved','typed','axiom','equiv','expects','applied']
    # Fact tags and object constants are separate namespaces. Their encodings
    # may overlap. All atomic predicates have residue 1 modulo 4.
    objects=set(vocabulary)-set(meta_heads)-{'if','fact','@','a','b','c','false'}
    codes={'false':0,'proved':0}
    for i,name in enumerate(sorted(objects,key=lambda s:(-vocabulary[s],s)),1):
        codes[name]=2*i
    for i,name in enumerate(sorted(meta_heads[1:],key=lambda s:(-vocabulary[s],s)),1):
        codes[name]=i
    macros={'@':(base['@'],('CI',1)),'if':e.mac['I'],
            'fact':(e.mac['I'],('CI',1)),**{x:base[x] for x in ('a','b','c')}}
    for name,v in codes.items():
        macros[name]=sp.serial([e.mac['Z']]+[('CI',1)]*v)
    return macros,codes

def layout(words,macros,rng):
    gram=Grammar()
    words=list(words)
    rng.shuffle(words)
    seq=[gram.intern(macros[tok]) for row in words for tok in row]
    while len(seq)>1:
        opts=[]
        for (l,r),n in Counter(zip(seq,seq[1:])).items():
            lead,z,d=gram.join_cost(l,r)
            if lead<=5 and z<=6 and d<=42:
                old=(gram.trees[l],gram.trees[r]) in gram.forms
                opts.append(((n-1+int(old),-d*rng.uniform(.5,1.5),rng.random()),l,r))
        if not opts:
            break
        _,l,r=max(opts)
        node=gram.intern((gram.trees[l],gram.trees[r]))
        i=0
        out=[]
        while i<len(seq):
            if i+1<len(seq) and seq[i]==l and seq[i+1]==r:
                out.append(node)
                i+=2
            else:
                out.append(seq[i])
                i+=1
        seq=out
    return sp.serial([gram.trees[i] for i in seq]),words

def build():
    basis=rows()
    words={name:word(t) for name,t in basis.items()}
    macros,codes=make_macros(basis)
    rng=random.Random(191733)
    best=None
    for _ in range(32):
        tree,order=layout(words.values(),macros,rng)
        score=(len(sp.nodes(tree)),sp.metrics(tree)['maximum_depth'])
        if best is None or score<best[0]:
            best=(score,tree,order)
    _,emit,order=best
    program=sp.apply_closed_splices(e.tree,{(503,2258):emit,(2258,3658):e.mac['Z']})
    assert sp.boundary(emit)==(0,0,False)
    sites=e.s.sites(program)
    raw=e.s.compact(sites)
    (HERE/'horn-program.sites.json').write_bytes(raw)
    info=dict(rows=len(basis),schemas=basis,codes=codes,
              order=[next(k for k,w in words.items() if w==v) for v in order],
              emitter=sp.metrics(emit),whole_source=sp.metrics(program),
              sha256=hashlib.sha256(raw).hexdigest())
    (HERE/'horn-source.json').write_text(json.dumps(info,indent=2)+'\n')
    print(info['rows'],info['emitter'],info['whole_source'],info['sha256'])

if __name__=='__main__':
    build()
