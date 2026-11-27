"""Small executable specification of the signed-code proposal, not a TM."""
from functools import lru_cache
from itertools import product
from math import isqrt
from pathlib import Path
import json


def pair(a,b):return (a+b)*(a+b+1)//2+b
def unpair(n):
    k=(isqrt(8*n+1)-1)//2;b=n-k*(k+1)//2
    return k-b,b
def neg(a):return a^1
def imp(a,b):return neg(a) if b==1 else 8*pair(a,b)+6
def rel(a,b):return 8*pair(a,b)+1
def eq(a,b):return 8*pair(a,b)+4
def all_(i,a):return 8*pair(i,a)+2
def padding(a):return imp(6,a)

@lru_cache(None)
def decode(n):
    # The special truth/falsity cases have the same semantics as the native
    # R(0,0) convention in every irreflexive structure.
    if n==0:return ('top',)
    if n==1:return ('bot',)
    r=n%8;a,b=unpair(n//8)
    if r in (0,1):body=('rel',a,b);negative=r==0
    elif r in (2,3):body=('all',a,decode(b));negative=r==3
    elif r in (4,5):body=('eq',a,b);negative=r==5
    else:body=('imp',decode(a),decode(b));negative=r==7
    return ('not',body) if negative else body

def encode(f):
    if f[0]=='top':return imp(1,1)
    if f[0]=='bot':return 1
    if f[0]=='not':return neg(encode(f[1]))
    if f[0]=='rel':return rel(f[1],f[2])
    if f[0]=='eq':return eq(f[1],f[2])
    if f[0]=='all':return all_(f[1],encode(f[2]))
    if f[0]=='imp':return imp(encode(f[1]),encode(f[2]))
    raise AssertionError(f)

@lru_cache(None)
def occurs(f):
    if f[0] in ('top','bot'):return frozenset()
    if f[0] in ('rel','eq'):return frozenset(f[1:])
    if f[0]=='not':return occurs(f[1])
    if f[0]=='all':return frozenset([f[1]])|occurs(f[2])
    if f[0]=='imp':return occurs(f[1])|occurs(f[2])
    raise AssertionError(f)

@lru_cache(100000)
def sat(f,mask,env):
    op=f[0]
    if op=='top':return True
    if op=='bot':return False
    if op=='not':return not sat(f[1],mask,env)
    if op=='imp':return not sat(f[1],mask,env) or sat(f[2],mask,env)
    if op=='eq':return env[f[1]]==env[f[2]]
    if op=='rel':
        a,b=env[f[1]],env[f[2]]
        return a!=b and bool(mask&(1<<(2*a+b)))
    if op=='all':
        for value in (0,1):
            changed=list(env);changed[f[1]]=value
            if not sat(f[2],mask,tuple(changed)):return False
        return True
    raise AssertionError(f)

def identity_certificate(a):
    k=lambda x,y:imp(x,imp(y,x))
    s=lambda x,y,z:imp(imp(x,imp(y,z)),imp(imp(x,y),imp(x,z)))
    first=k(a,imp(a,a));second=k(a,a);major=s(a,imp(a,a),a)
    middle=imp(imp(a,imp(a,a)),imp(a,a))
    assert major==imp(first,middle)
    assert middle==imp(second,imp(a,a))
    assert imp(neg(neg(a)),a)==imp(a,a)
    assert k(1,neg(a))==imp(1,a) # EFQ is this single K instance.

def main():
    for n in range(4096):
        assert neg(neg(n))==n
        assert all(i<n for i in occurs(decode(n)))
        assert padding(n)>n and padding(n)>1
        assert imp(n,n)!=n
        identity_certificate(n)
    assert imp(3,1)==2 and imp(1,1)==0
    assert encode(decode(62))==3 and encode(decode(62))!=62
    masks=[0,2,4,6];environments=[tuple(bits[i%3] for i in range(16)) for bits in product((0,1),repeat=3)]
    checks=0
    for mask in masks:
        for env in environments:
            for a in range(256):
                value=sat(decode(a),mask,env)
                assert sat(decode(neg(a)),mask,env)==(not value)
                assert sat(decode(padding(a)),mask,env)==value
                assert sat(decode(encode(decode(a))),mask,env)==value
                checks+=3
            for a,b in product(range(32),repeat=2):
                assert sat(decode(imp(a,b)),mask,env)==(not sat(decode(a),mask,env) or sat(decode(b),mask,env))
                checks+=1
    report={'status':'PASS_SMALL_SIGNED_CODE_SPECIFICATION_CHECKS',
        'involution_identity_freshness_padding_cases':4096,'semantic_cases':checks,
        'finite_models':'All four irreflexive binary relations on a two-element domain; eight valuations',
        'old_code_homomorphism_possible':False,'raw_decoder_reencoder_identity':False,
        'counterexample_raw_code':62,'its_normal_form':3,'N3':2,'N1':0,
        'native_source_implemented':False,'kernel_checked':False,
        'scope':'Tests supplement structural arguments; no full calculus or machine equivalence theorem.'}
    Path(__file__).with_name('signed-code-check.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report))


if __name__=='__main__':main()
