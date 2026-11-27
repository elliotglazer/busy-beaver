"""Exact closing/free substitution used by the admissible GEN proof translation.
This is a local prototype, not a full first-order proof compiler.
"""
from pathlib import Path
import random,json
from epsilon_codec import (unpair,I,E,B,V,EPS,Bound,scoped,instantiate,critical,
                           rand_ast,encode,decode,valuation)

def transform(n,x,t,mode='f',depth=0,closing=False):
    if mode=='f':
        if n in(0,1):return n
        a,b=unpair(n//2 if n%2==0 else(n-3)//2)
        m='f'if n%2==0 else't';ctor=I if m=='f'else E
        return ctor(transform(a,x,t,m,depth,closing),transform(b,x,t,m,depth,closing))
    if n==0:return 0
    if n%2==0:
        a,b=unpair((n-2)//2)
        return B(transform(a,x,t,'t',depth,closing),transform(b,x,t,'t',depth,closing))
    if n%4==1:
        return (Bound(depth)if closing else t)if n==V(x)else n
    if n%8==3:return EPS(transform((n-3)//8,x,t,'f',depth+1,closing))
    return n

def close(n,x,mode='f'):return transform(n,x,0,mode,closing=True)
def subst(n,x,t,mode='f'):
    assert scoped(t,'t',0)
    return transform(n,x,t,mode)

def main():
    r=random.Random(4195);counts={}
    for _ in range(2000):
        x=r.randrange(3);a=encode(rand_ast(r,'f',5,0));t=encode(rand_ast(r,'t',4,0))
        assert scoped(close(a,x),'f',1)
        assert instantiate(close(a,x),t)==subst(a,x,t)
        m=3;model=(m,[[r.randrange(m)for _ in range(m)]for _ in range(m)],
          [[bool(r.randrange(2))for _ in range(m)]for _ in range(m)],
          [r.randrange(m)for _ in range(3)])
        values=list(model[3]);values[x]=valuation(decode(t,'t'),model)
        changed=(*model[:3],values)
        assert valuation(decode(subst(a,x,t),'f'),model)==valuation(decode(a,'f'),changed)
    counts['close_open_equals_free_substitution']=2000
    counts['nested_EPS_free_substitution_semantics']=2000
    for _ in range(2000):
        x=r.randrange(3);a=encode(rand_ast(r,'f',5,1))
        t=encode(rand_ast(r,'t',3,0));s=encode(rand_ast(r,'t',3,0))
        left=subst(critical(a,t),x,s)
        right=critical(subst(a,x,s),subst(t,x,s,'t'))
        assert left==right
    counts['critical_family_stable_under_GEN_substitution']=2000
    report={'status':'GEN_SUBSTITUTION_PROTOTYPE_PASS','counts':counts,
      'scope':'Exact numerical closing/free substitution plus finite semantic and critical-family checks; not a full proof compiler.'}
    Path(__file__).with_suffix('.json').write_text(json.dumps(report,indent=2)+'\n',encoding='utf-8')
    print(json.dumps(report))
if __name__=='__main__':main()
