"""Independent integer checks of the reciprocal-node interpolation identities."""
from fractions import Fraction
from math import factorial,comb,gcd,lcm
import json,random

def mul(a,b):
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): c[i+j]+=x*y
    return c

def evaluate(a,x):
    z=0
    for c in reversed(a): z=z*x+c
    return z

def polynomial(values):
    r=len(values)
    F=[0]*r
    for j,A in enumerate(values,1):
        term=[1]
        for k in range(1,r+1):
            if k!=j: term=mul(term,[1,k])
        coef=A*(-1)**(r-j)*comb(r-1,j-1)*j**(r-1)
        for k,v in enumerate(term): F[k]+=coef*v
    while len(F)>1 and F[-1]==0: F.pop()
    return factorial(r-1),F

def run():
    rng=random.Random(271126)
    nodes=leading=divisibilities=0
    for r in range(2,13):
        for _ in range(20):
            A=[0]+[rng.randrange(-100,101) for _ in range(r-1)]
            H,F=polynomial(A)
            for j,a in enumerate(A,1):
                assert evaluate(F,Fraction(-1,j))==H*a
                nodes+=1
            D=len(F)-1
            if D>0:
                for k in range(1,2*r+6):
                    scaled=k**D*evaluate(F,Fraction(-1,k))
                    assert scaled.denominator==1
                    assert int(scaled)%k==((-1)**D*F[-1])%k
                    if F[-1]%k:
                        assert (evaluate(F,Fraction(-1,k))/H).denominator!=1
                    leading+=1
            for c in (1,2,5,17):
                mods=[1+j*c for j in range(1,r+1)]
                R=lcm(*mods)
                product=1
                for m in mods: product*=m
                assert H*R%product==0
                divisibilities+=1
    return {'status':'PASS','reciprocal_node_identities':nodes,'leading_coefficient_congruences':leading,
            'progression_common_multiple_checks':divisibilities,
            'scope':'Exact finite algebra checks; asymptotic and B-resource bounds are paper arguments.'}

if __name__=='__main__': print(json.dumps(run(),indent=2))