"""Bounded intended-model checks for the candidate elementary function algebra.
Passing these checks does not prove consistency or the reverse interpretation.
"""
import json,hashlib
from pathlib import Path
from functools import lru_cache
import efa_algebra as a
LIMIT=1000000

@lru_cache(maxsize=65536)
def ev(f,x):
    if x>LIMIT:raise OverflowError('bounded evaluator limit')
    if f==0:return 0
    if f%4==1:
        if f==a.S:return x+1
        if f in (a.L,a.R):return a.unpair(x)[0 if f==a.L else 1]
        u,v=a.unpair(x)
        if f==a.ADD:return u+v
        if f==a.MUL:return u*v
        if f==a.EXP:
            if v and u and v*u.bit_length()>40:raise OverflowError('bounded power')
            out=u**v
            if out>LIMIT:raise OverflowError('bounded power result')
            return out
        if f==a.MIN:return min(u,v)
        return 0
    p,q=a.unpair(f//4)
    if f%4==0:return ev(p,ev(q,x))
    if f%4==3:return a.pair(ev(p,x),ev(q,x))
    n,param=a.unpair(x);v=ev(p,param)
    for i in range(n):
        candidate=a.unpair(ev(q,a.pair(i,a.pair(v,param))))[0]
        bound=a.unpair(ev(q,a.pair(i,param)))[1]
        v=min(candidate,bound)
    return v


def tests():
    cases=0
    for f in (a.Z,a.S,a.L,a.R):
        for g in (a.Z,a.S,a.L,a.R):
            for h in (a.Z,a.S,a.L,a.R):
                for tag in range(17):
                    left,right=a.axiom(tag,f,g,h)
                    for x in range(16):
                        assert ev(left,x)==ev(right,x),(tag,f,g,h,x)
                        cases+=1
    # The recursion bound receives only (n,param), never the previous result.
    step=a.P(a.C(a.S,a.C(a.L,a.R)),a.C(a.S,a.L))
    f=a.BR(a.Z,step)
    for n in range(8):
        for p in range(4):assert ev(f,a.pair(n,p))==n
    data={'status':'PASS_BOUNDED_INTENDED_MODEL_CHECKS','axiom_instances_at_inputs':cases,
          'recursion_examples':32,'largest_allowed_input':LIMIT,
          'formal_soundness_proof':False,'reverse_EFA_interpretation':'OPEN',
          'source_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
    Path(__file__).with_suffix('.test.json').write_text(json.dumps(data,indent=2)+'\n')
    print(json.dumps(data))

if __name__=='__main__':tests()
