"""Independent scoped specification, native decoder and protected-name audit."""
from build_gate import term,D
from oracle import imp,neg,conj,either,iff,all_,exists,mem,eq,filt,canonical
import json
def descend(p,h,d):
    def label(a):
        if a=='A':return p
        if a=='D':return d
        if a=='H':return h
        if isinstance(a,tuple):
            assert a==('+','A',3)
            return p+3
        return a
    def matrix(x,b):
        if p==0:return neg(('false',))
        if p==1:return ('false',)
        return conj(filt(x,b),mem(901,b))
    def dec(a):
        if a==1:return ('false',)
        if a=='A':return matrix(1,2)
        op,l,r=a
        if op=='Q':return all_(label(r),dec(l))
        if op=='I':return imp(dec(l),dec(r))
        return {'E':eq,'M':mem}[op](label(l),label(r))
    def le(x,y):
        return all_('probe',imp(mem(x,'probe'),mem(y,'probe')))
    def seed(c):
        return exists('a',conj(mem('a',c),neg(exists('v',conj(le('v','a'),mem('v','a'))))))
    def both(i,c,q):return all_(i,imp(mem(i,c),q))
    def join(x,y,u):return all_('v',iff(mem('v',u),either(le(x,'v'),le(y,'v'))))
    bound=exists('dom',conj(seed('dom'),both('a','dom',both('b','dom',exists('u',conj(mem('u','dom'),join('a','b','u')))))))
    sep=exists('out',all_('i',iff(mem('i','out'),conj(mem('i',2),matrix('i',2)))))
    e,m=eq(h,d),mem(h,d)
    wanted=conj(imp(e,all_(p,e)),imp(m,all_(p,m)),imp(e,eq(d,h)),bound,sep)
    env=list(dict.fromkeys([2,h,d,901,p]))
    assert canonical(dec(term()),env)==canonical(wanted,env),(p,h,d)
    return canonical(wanted,env)!=canonical(conj(imp(e,all_(p,e)),imp(m,all_(p,m)),imp(e,eq(d,h)),sep),env)
if __name__=='__main__':
    count=0
    for p in [*range(9),1000]:
        for h,d in [(7,8),(7,7),(2,2),(1,2),(2,p+3),(p+3,1)]:
            if p==h or p==d:continue
            assert descend(p,h,d)
            count+=1
    def pair(a,b):return b*b+a if a<b else a*a+a+b
    def perm(n):
        for c in [(3,17,5),(4,10),(6,26)]:
            if n in c:return c[(c.index(n)+1)%len(c)]
        return n
    assert sorted(map(perm,range(27)))==list(range(27))
    ys=[perm(1+pair(0,j)) for j in range(6)]
    reserved=[perm(1+pair(1,j)) for j in range(3)]
    assert ys==list(range(1,7)) and reserved==[17,10,26]
    out=dict(scopedComparisons=count,minusSeedRejected=True,canonicalLabels=ys,reserved=reserved,
             permutation='(3 17 5)(4 10)(6 26)',zero='truth',one='false')
    (D/'gate-receipt.json').write_text(json.dumps(out,indent=2)+'\n')
    print(out)
