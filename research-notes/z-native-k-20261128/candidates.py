from context import *
from zschema import simplify,parts
def gate(mode):
    if mode.startswith('K'):
        from hull import make
        return make(mode)
    if mode.startswith('old'):
        return term('small-anchor-frege-fuse'+('-rowrev' if 'rev' in mode else ''))
    x,a,k=1,2,3
    p='A';s=('+',p,3)
    def sub(i,j,l):return Q(l,I(M(l,i),M(l,j)))
    def inside(i,j,z):return Q(i,I(M(i,j),z))
    upper=I(M(x,s),p)
    lower=I(sub(x,a,k),I(O(p,W(M(a,s),sub(a,x,k))),M(x,s)))
    climb=Q(a,I(M(a,s),I(sub(x,a,k),sub(a,x,k))))
    seed=inside(x,s,N(I(sub(x,s,a),climb)))
    filt=Q(x,W(lower,upper) if 'rev' in mode else W(upper,lower))
    guard=I(Q(x,p),seed)
    sch=ex(s,W(guard,filt) if 'first' in mode else W(filt,guard))
    v1,v2,sym,_=parts('plain')
    return simplify(N(I(v1,I(v2,N(W(sym,sch))))))
