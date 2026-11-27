"""Executable reference contradiction search for the ground Q presentation.
Running this file checks a small explicit proof only. search() is the complete
unbounded search specification and is deliberately NOT run on the laptop.
No bounded arithmetic cutoff is part of search(), so its specification remains
complete. A Turing/register-machine implementation is still to be completed.
"""
import json
from pathlib import Path
from math import isqrt
from itertools import count
AXIOMS=json.loads(Path(__file__).with_name('q-axioms.json').read_text(encoding='utf-8'))
TARGET=7

def pair(a,b):return (a+b)*(a+b+1)//2+b

def unpair(n):
    a=(isqrt(8*n+1)-1)//2
    y=n-a*(a+1)//2
    return a-y,y

def unpack4(n):
    a,n=unpair(n);b,n=unpair(n);c,d=unpair(n)
    return a,b,c,d

def pack4(a,b,c,d):return pair(a,pair(b,pair(c,d)))

def formula(t,env):
    if isinstance(t,str):return int(t) if t.isdigit() else env[t]
    op,a,b=t;a=formula(a,env);b=formula(b,env)
    return 2*pair(a,b)+(op=='E')

def axiom(index,a=0,b=0,c=0,u=0):
    return formula(AXIOMS[index][1],dict(a=a,b=b,c=c,u=u))

def axiom_proof(index,a=0,b=0,c=0,u=0):
    return 1+pair(index,pack4(a,b,c,u))

def mp_proof(major,minor):return 1+pair(10,pair(major,minor))

def proof_value(p):
    if p==0:return 0
    tag,args=unpair(p-1)
    if tag<10:return axiom(tag,*unpack4(args))
    if tag!=10:return None
    major,minor=unpair(args)
    assert major<p and minor<p
    f=proof_value(major);a=proof_value(minor)
    if f is None or a is None or f%2:return None
    antecedent,conclusion=unpair(f//2)
    return conclusion if a==antecedent else None

def search():
    for p in count():
        if proof_value(p)==TARGET:return p

if __name__=='__main__':
    # Derive reflexivity E(0,0) using PS and common-origin equality.
    ps=axiom_proof(0)
    ps0=2*pair(3,2*pair(1,0))
    g=axiom_proof(7,0,0,ps0,0)
    refl=mp_proof(mp_proof(g,ps),ps)
    assert proof_value(refl)==1
    wrong=mp_proof(g,0)
    assert proof_value(wrong) is None
    result={'status':'PASS_SMALL_EXPLICIT_DERIVATION','theorem':'E(0,0)',
      'formula_code':1,'proof_code':str(refl),'nodes_evaluated':5,
      'invalid_MP_rejected':True,'full_search_executed':False,
      'target_code':TARGET,'target':'E(s(0),0)'}
    Path(__file__).with_name('q-reference-search-check.json').write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
    print(json.dumps(result))
