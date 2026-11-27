from itertools import product
from pathlib import Path
import json
P=frozenset(range(3))
types=[(frozenset(i for i in P if mask>>i&1),p) for mask in range(1,7) for p in P if not(mask>>p&1)]
def value(k,S,p,n):
    assert S and S<P and p in P-S
    return (k,S,p,n)
def R(v,w): return w[2] in v[1]
def E(v,w): return v[2]==w[2] and v[1]<=w[1] and (v==w or v[3]<w[3])
def F(v,w): return E(v,w) and E(w,v)
def h5(v,target): return value(target,v[1],v[2],v[3]+1)
def comp(v,target): return value(target,P-v[1],min(v[1]),0)
vals=[value(k,S,p,n) for k,(S,p),n in product(range(3),types,range(2))]
transports=0
for v in vals:
    assert E(v,v) and not R(v,v)
    for k in range(4): assert E(v,h5(v,k))
    for w in vals:
        assert F(v,w)==(v==w)
        if E(v,w):
            for q in vals:
                assert not R(v,q) or R(w,q)
                assert R(q,v)==R(q,w)
                transports+=1
xs=[value(0,S,p,n) for (S,p),n in product(types,range(2))]
ys=[value(1,S,p,n) for (S,p),n in product(types,range(2))]
us=[value(3,S,p,n) for (S,p),n in product(types,range(2))]
cases=0
for x,y in product(xs,ys):
    z=comp(x,2)
    for u in us:
        assert not F(u,y)
        assert R(z,u)==((not R(x,u)) or F(u,y))
        cases+=1
a=value(0,frozenset({0}),2,0)
b=value(1,frozenset({0,1}),2,1)
q=value(2,frozenset({0}),1,0)
assert E(a,b) and R(b,q) and not R(a,q)
report={'status':'BOUNDED_SORTED_PROFILE_MODEL_CHECK_PASS','profile_types':len(types),'sample_values':len(vals),'transport_probes':transports,'cadj_point_probes':cases,'counterexample':{'Eab':E(a,b),'Rbq':R(b,q),'Raq':R(a,q)},'scope':'Finite diagnostics supporting the written all-instance model proof; no native or kernel theorem.'}
Path(__file__).with_name('f-cadj-sorted-profile-check.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(report))
