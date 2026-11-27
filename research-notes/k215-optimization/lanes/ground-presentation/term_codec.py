"""Small reference implementation of the proposed total numeral codec.
Only bounded constructor checks run as a script. Do not numerically instantiate
the full K axiom: its deeply nested Cantor encoding would be enormous.
"""
from functools import lru_cache
from math import isqrt
import json
from pathlib import Path

def pair(a,b):return (a+b)*(a+b+1)//2+b

def unpair(n):
    s=(isqrt(8*n+1)-1)//2
    b=n-s*(s+1)//2
    return s-b,b

I=('I',); M=('m',); P0=('p0',); P1=('p1',)

def canonical(op,*args):
    # Only unconditional RA identities; no K assumption enters these checks.
    if op=='plus' and args[0]==args[1]:return args[0]
    if op=='seq' and args[0]==I:return args[1]
    if op=='seq' and args[1]==I:return args[0]
    if op=='conv' and args[0]==I:return I
    if op=='conv' and args[0][0]=='conv':return args[0][1]
    return (op,*args)

@lru_cache(None)
def decode(n):
    assert n>=0
    if n==0:return I
    q,tag=divmod(n,4)
    if tag==3:return canonical('neg',decode(q))
    a,b=unpair(q)
    if tag==0:return canonical('plus',decode(a),decode(b))
    if tag==2:return canonical('seq',decode(a),decode(b))
    if a==1:return canonical('conv',decode(b))
    if a==0 and b<3:return (M,P0,P1)[b]
    return I


def plus(a,b):return 4*pair(a,b)
def seq(a,b):return 4*pair(a,b)+2
def neg(a):return 4*a+3
def conv(a):return 4*pair(1,a)+1


def context_apply(h,t):
    while h:
        payload,tag=divmod(h-1,4)
        if tag==0:h=payload;t=neg(t)
        elif tag==1:h=payload;t=conv(t)
        else:
            h,sibling=unpair(payload)
            t=(plus if tag==2 else seq)(t,sibling)
    return t

if __name__=='__main__':
    assert [decode(n) for n in (0,1,9,21)]==[I,M,P0,P1]
    for n in range(5001):decode(n)
    cases=0
    for a in range(64):
        for op,enc in [('neg',neg),('conv',conv)]:
            assert decode(enc(a))==canonical(op,decode(a));cases+=1
        for b in range(64):
            for op,enc in [('plus',plus),('seq',seq)]:
                assert decode(enc(a,b))==canonical(op,decode(a),decode(b));cases+=1
    result={'status':'PASS_BOUNDED_CONSTRUCTOR_LEMMA_CHECK','decoded_initial_codes':5001,
            'constructor_cases':cases,'canonicalization':'only valid unconditional RA identities',
            'unbounded_lemma':'case split as described in research/ground-presentation.txt',
            'no_machine_or_full_proof_search_executed':True}
    Path(__file__).with_name('term-codec-check.json').write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
    print(json.dumps(result))
