"""Ground Horn EFA candidate: 22 axiom templates, AX/MP only.

Finite algebra equations are inherited read-only from efa_algebra.py. The
induction rule is a three-premise Goodstein rule on closed elementary-function
terms. Full comparison with EFA-1 remains a separate proof obligation.
"""
import argparse,json,hashlib
from pathlib import Path
from efa_algebra import C,P,BR,I,B,T,D,Z,S,L,R,pair,unpair,seq,unseq,axiom as equation

E=lambda a,b:2*pair(a,b)+1
Imp=lambda a,b:2*pair(a,b)
TARGET=E(Z,C(S,Z))


def axiom(i,a=0,b=0,c=0):
    if i<17:
        x,y=equation(i,a,b,c)
        return E(x,y)
    if i==17:return Imp(E(c,a),Imp(E(c,b),E(a,b)))
    if i==18:return Imp(E(a,b),E(C(a,c),C(b,c)))
    if i==19:return Imp(E(a,b),E(C(c,a),C(c,b)))
    if i==20:return Imp(E(C(L,a),C(L,b)),Imp(E(C(R,a),C(R,b)),E(a,b)))
    if i==21:return Imp(E(C(a,B),C(b,B)),Imp(E(C(a,T),C(c,D(a))),Imp(E(C(c,D(b)),C(b,T)),E(a,b))))
    return None


def check_steps(steps,history=False):
    out=[]
    for ins in steps:
        if not ins or any(not isinstance(x,int) or x<0 for x in ins):return None
        value=None
        if ins[0]==0 and len(ins)==5:value=axiom(*ins[1:])
        elif ins[0]==1 and len(ins)==3 and ins[1]<len(out) and ins[2]<len(out):
            major,minor=out[ins[1]],out[ins[2]]
            if major%2==0:
                a,b=unpair(major//2)
                if a==minor:value=b
        if value is None:return None
        out.append(value)
    return out if history else out[-1] if out else None


def check_code(n):
    rows=unseq(n)
    if rows is None:return None
    data=[unseq(row) for row in rows]
    return check_steps(data)


def search(limit=None):
    n=0
    while limit is None or n<limit:
        if check_code(n)==TARGET:return n
        n+=1
    return None


class Proof:
    def __init__(self):self.steps=[];self.values=[]
    def put(self,row):
        self.steps.append(row);value=check_steps(self.steps)
        assert value is not None,row
        self.values.append(value);return len(self.steps)-1
    def ax(self,i,a=Z,b=Z,c=Z):return self.put([0,i,a,b,c])
    def mp(self,major,minor):return self.put([1,major,minor])
    def eq(self,i):
        assert self.values[i]%2
        return unpair(self.values[i]//2)
    def common(self,p,q):
        x,a=self.eq(p);y,b=self.eq(q);assert x==y
        return self.mp(self.mp(self.ax(17,a,b,x),p),q)
    def refl(self,a):
        p=self.ax(1,a);return self.common(p,p)
    def sym(self,p):return self.common(p,self.refl(self.eq(p)[0]))
    def trans(self,p,q):
        assert self.eq(p)[1]==self.eq(q)[0]
        return self.common(self.sym(p),q)
    def compose_left(self,p,c):
        a,b=self.eq(p);return self.mp(self.ax(18,a,b,c),p)
    def compose_right(self,c,p):
        a,b=self.eq(p);return self.mp(self.ax(19,a,b,c),p)
    def pair_cong(self,p,q):
        a,b=self.eq(p);c,d=self.eq(q)
        x,y=P(a,c),P(b,d)
        left=self.trans(self.trans(self.ax(3,a,c),p),self.sym(self.ax(3,b,d)))
        right=self.trans(self.trans(self.ax(4,a,c),q),self.sym(self.ax(4,b,d)))
        return self.mp(self.mp(self.ax(20,x,y),left),right)
    def induct(self,base,step1,step2,f,g,w):
        return self.mp(self.mp(self.mp(self.ax(21,f,g,w),base),step1),step2)


def tests():
    p=Proof()
    a=p.ax(1,S);b=p.ax(1,L)
    pairproof=p.pair_cong(a,b)
    assert p.eq(pairproof)==(P(C(S,I),C(L,I)),P(S,L))
    base=p.refl(C(Z,B))
    first=p.trans(p.ax(2,T),p.sym(p.ax(2,D(Z))))
    second=p.sym(first)
    end=p.induct(base,first,second,Z,Z,Z)
    assert p.eq(end)==(Z,Z)
    code=seq([seq(row) for row in p.steps]);assert check_code(code)==E(Z,Z)
    bad=[row[:] for row in p.steps];bad[-1]=[1,0,0]
    assert check_steps(bad) is None
    bad=[row[:] for row in p.steps];bad[-1][2]=pairproof
    assert check_steps(bad) is None
    assert axiom(22) is None
    assert search(20000) is None
    result={'status':'PASS_CANDIDATE_HORN_CHECKS','templates':22,'parameters':3,
            'proof_rules':['AX','MP'],'propositional_logic_axioms':0,
            'pair_congruence':'derived via projections and pair extensionality',
            'induction_premises':3,'target_numeric':TARGET,
            'proof_steps':len(p.steps),'proof_code_bits':code.bit_length(),
            'negative_controls':3,'search_prefix':20000,
            'EFA_reverse_comparison':'OPEN','literal_binary_tm':False,'state_count':None,
            'source_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
    Path(__file__).with_suffix('.test.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result))

if __name__=='__main__':
    parser=argparse.ArgumentParser();parser.add_argument('--test',action='store_true')
    parser.add_argument('--search-limit',type=int);args=parser.parse_args()
    if args.test:tests()
    if args.search_limit is not None:print(search(args.search_limit))
