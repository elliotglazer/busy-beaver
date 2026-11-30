"""Independent de-Bruijn reading of the emitted sentence using the native tags."""
from rank import *
def bind(i,env):
    return len(env)-1-env.index(i) if i in env else ('free',i)
def read(t,env):
    k,*args=tag(t)
    if k=='true':return ('true',)
    if k=='val':return ('at',*(bind(i,env) for i in args))
    a,b=args
    if k==0:return ('implies',read(a,env),read(b,env))
    if k==1:return ('false',) if a==b else ('member',bind(a,env),bind(b,env))
    if k==2:return ('forall',read(b,[a]+env))
    if k==3:return ('equal',bind(a,env),bind(b,env))
    raise ValueError(t)
def expect(t,env,inner):
    op,*vs=t
    if op=='bot':return ('false',)
    if op=='native_body':
        # The inherited free labels are 0 for the containing set of the
        # moved point and 1 for the domain. Retain their de-Bruijn levels
        # within the new binders and leave all locally bound names alone.
        rename=[0 if s=='a' else 1 if s=='d' else ('outer',s) for s in env]
        return read(inner,rename)
    if op in ('mem','eq','val'):
        if op=='mem' and vs[0]==vs[1]:return ('false',)
        return ({'mem':'member','eq':'equal','val':'at'}[op],*(bind(v,env) for v in vs))
    if op=='all':return ('forall',expect(vs[1],[vs[0]]+env,inner))
    return ('implies',expect(vs[0],env,inner),expect(vs[1],env,inner))
def check_formula(ops):
    orig=flatten(tree((155,1,0)));_,berkeley,_=replay(orig)
    _,body,_=replay(orig[79:730]);B=body.term
    # Check the precise open subformula, not just its constituent operators.
    def atom(i,j):return add(leaf_pair(i,j),1)
    def all_(i,t):return add(leaf_pair(i,t),2)
    def neg(t):return leaf_pair(t,1)
    def ex_(i,t):return neg(all_(i,neg(t)))
    transitive=all_(0,leaf_pair(atom(0,1),all_(2,leaf_pair(atom(2,0),atom(2,1)))))
    outer=ex_(0,all_(1,leaf_pair(transitive,leaf_pair(atom(0,1),B))))
    assert read(outer,[])==read(berkeley.term,[])
    _,result,_=replay(ops);assert read(result.term,[])==expect(TARGET,[],B)
    return {'donorFoundationEnd':50,'donorBodyStart':79,'donorBodyStop':730,'donorOps':len(orig)}
if __name__=='__main__':print(check_formula(program()))

