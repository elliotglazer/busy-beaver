"""PRA iteration ground Horn axioms consumed by an AX/MP-only search engine.
No logical axiom schemes or variable substitution are required.
This file supplies a reference interpreter and small checked derivations.
"""
from __future__ import annotations
import argparse
import hashlib
import json
from pathlib import Path
from time import perf_counter
from pra_algebra import C, P, Rec, I as ID, B, T, D, Z, S, L, R, pair, unpair
from pra_search import seq, unseq


def E(a,b): return 2*pair(a,b)+1
def Imp(a,b): return 2*pair(a,b)
TARGET=E(Z,S)


def axiom(i,a=0,b=0,c=0):
    i=i if i<5 else i+1  # dense production IDs omit the derived eta row
    if i==0: return E(C(C(a,b),c),C(a,C(b,c)))
    if i==1: return E(C(a,ID),a)
    if i==2: return E(C(Z,a),Z)
    if i==3: return E(C(L,P(a,b)),a)
    if i==4: return E(C(R,P(a,b)),b)
    if i==5: return E(P(C(L,a),C(R,a)),a)
    if i==6: return E(C(Rec(a,b),B),a)
    if i==7: return E(C(Rec(a,b),T),C(b,Rec(a,b)))
    if i==8: return Imp(E(c,a),Imp(E(c,b),E(a,b)))
    if i==9: return Imp(E(a,b),E(C(a,c),C(b,c)))
    if i==10:return Imp(E(a,b),E(C(c,a),C(c,b)))
    if i==11:return Imp(E(C(L,a),C(L,b)),Imp(E(C(R,a),C(R,b)),E(a,b)))
    if i==12:return Imp(E(C(a,B),b),Imp(E(C(a,T),C(c,a)),E(a,Rec(b,c))))
    return None


def check_steps(steps,history=False):
    values=[]
    for ins in steps:
        if not ins or any(not isinstance(x,int) or x<0 for x in ins): return None
        if ins[0]==0 and len(ins)==5:
            value=axiom(*ins[1:])
        elif ins[0]==1 and len(ins)==3 and ins[1]<len(values) and ins[2]<len(values):
            major,minor=values[ins[1]],values[ins[2]]
            if major%2: return None
            premise,value=unpair(major//2)
            if premise!=minor: return None
        else: return None
        if value is None:return None
        values.append(value)
    return values if history else values[-1] if values else None


def check_code(n):
    rows=unseq(n)
    return None if rows is None else check_steps([unseq(row) for row in rows])


def search(limit=None):
    n=0
    while limit is None or n<limit:
        if check_code(n)==TARGET:return n
        n+=1
    return None


class Proof:
    def __init__(self):self.steps=[];self.values=[]
    def add(self,ins):
        self.steps.append(ins)
        out=check_steps(self.steps)
        assert out is not None,ins
        self.values.append(out)
        return len(self.steps)-1
    def ax(self,i,a=0,b=0,c=0):
        assert i!=5, "eta is a derived identity"
        return self.add([0,i if i<5 else i-1,a,b,c])
    def mp(self,major,minor):return self.add([1,major,minor])
    def eq(self,i):
        assert self.values[i]%2
        return unpair(self.values[i]//2)
    def common(self,p,q):
        x,a=self.eq(p);y,b=self.eq(q);assert x==y
        return self.mp(self.mp(self.ax(8,a,b,x),p),q)
    def refl(self,a):
        p=self.ax(1,a)
        return self.common(p,p)
    def sym(self,p):return self.common(p,self.refl(self.eq(p)[0]))
    def trans(self,p,q):
        assert self.eq(p)[1]==self.eq(q)[0]
        return self.common(self.sym(p),q)
    def congr(self,tag,p,c):
        a,b=self.eq(p)
        return self.mp(self.ax(tag,a,b,c),p)
    def unique(self,base,step,f,g,h):
        return self.mp(self.mp(self.ax(12,f,g,h),base),step)
    def pair_congruence(self,p,q):
        a,b=self.eq(p);c,d=self.eq(q)
        f,g=P(a,c),P(b,d)
        left=self.trans(self.trans(self.ax(3,a,c),p),self.sym(self.ax(3,b,d)))
        right=self.trans(self.trans(self.ax(4,a,c),q),self.sym(self.ax(4,b,d)))
        return self.mp(self.mp(self.ax(11,f,g),left),right)
    def rec_congruence(self,p,q):
        """Derive Rec(g,h)=Rec(g',h') from g=g' and h=h'."""
        g,g1=self.eq(p);h,h1=self.eq(q);f=Rec(g,h)
        base=self.trans(self.ax(6,g,h),p)
        step=self.trans(self.ax(7,g,h),self.congr(9,q,f))
        return self.unique(base,step,f,g1,h1)


def self_test():
    start=perf_counter()
    proof=Proof()
    base=proof.ax(2,B)
    step=proof.trans(proof.ax(2,T),proof.sym(proof.ax(2,Z)))
    u=proof.unique(base,step,Z,Z,Z)
    assert proof.eq(u)==(Z,Rec(Z,Z))
    g=proof.ax(1,L);h=proof.ax(1,R)
    pair_final=proof.pair_congruence(g,h)
    assert proof.eq(pair_final)==(P(C(L,ID),C(R,ID)),P(L,R))
    f=P(C(L,S),C(R,S))
    el=proof.ax(3,C(L,S),C(R,S));er=proof.ax(4,C(L,S),C(R,S))
    eta=proof.mp(proof.mp(proof.ax(11,f,S),el),er)
    assert proof.eq(eta)==(f,S)
    final=proof.rec_congruence(g,h)
    expected=(Rec(C(L,ID),C(R,ID)),Rec(L,R))
    assert proof.eq(final)==expected
    coded=seq([seq(row) for row in proof.steps])
    assert check_code(coded)==E(*expected)
    bad=[row[:] for row in proof.steps];bad[-1]=[1,0,0]
    assert check_steps(bad) is None
    assert check_code(coded)!=TARGET
    assert search(20000) is None
    return {'status':'PASS','presentation':'PRA iteration ground Horn with AX and MP only',
            'axiom_templates':12,'eta_is_derived':True,'maximum_unrestricted_parameters':3,
            'propositional_logic_axioms':0,'variable_substitution':False,
            'rec_congruence_is_derived':True,'pair_congruence_is_derived':True,'target_numeric':TARGET,
            'test_proof_steps':len(proof.steps),'test_proof_bits':coded.bit_length(),
            'negative_controls':2,'bounded_search_codes':20000,
            'seconds':perf_counter()-start,
            'sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
            'literal_binary_tm':False,'state_count':None}


if __name__=='__main__':
    parser=argparse.ArgumentParser();parser.add_argument('--self-test',action='store_true')
    parser.add_argument('--search',action='store_true');parser.add_argument('--search-limit',type=int)
    args=parser.parse_args()
    if args.self_test:print(json.dumps(self_test(),indent=2))
    if args.search or args.search_limit is not None:print(search(args.search_limit))
