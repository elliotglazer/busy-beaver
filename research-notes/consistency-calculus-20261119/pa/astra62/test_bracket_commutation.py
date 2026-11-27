"""Finite regression for the literal ground-substitution lemma and UI."""
from descent_price import k

def replace(tree, x, value):
    return k.instantiate(tree,{x:value})

def conjunction(p,q):
    return k.neg(k.imp(p,k.neg(q)))

def universal(pred):
    return conjunction(k.app(pred,'zero'), k.app(pred,k.suc(k.mu(pred))))

def sub_body(x,z):
    return k.imp(k.eq(z,x), k.eq(k.add(z,x), k.add(x,z)))

if __name__=='__main__':
    terms=['x','z','y','zero',k.app('x','y'),k.app('z','x')]
    terms += [k.app(a,b) for a in terms[:] for b in terms[:]]
    vals=['zero',k.suc('zero'),k.mu(k.app('K','false')),k.app('x','y')]
    for u in terms:
        for v in vals:
            assert replace(k.abstract('z',u),'x',v)==k.abstract('z',replace(u,'x',v))
    x='x'
    nested=universal(k.abstract('z',sub_body(x,'z')))
    for v in vals[:3]:
        assert replace(nested,x,v)==universal(k.abstract('z',sub_body(v,'z')))
    print(len(terms)*len(vals),'literal bracket commutations and 3 nested quantifier tests passed')
