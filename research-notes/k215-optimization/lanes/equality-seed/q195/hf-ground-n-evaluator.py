"""All-input HF evaluator specification and bounded checks for the exact ground N rows.
No Lean theorem or full-machine nonhalting claim is made by this script.
"""
from pathlib import Path
from math import isqrt
from functools import lru_cache
from itertools import product
import json,hashlib
BASE=Path(__file__).parent
Q=BASE.parent.parent/'q-machine'
AXIOMS=json.loads((Q/'prefix-seed-n-source.json').read_text())['axioms']
def pair(a,b):return (a+b)*(a+b+1)//2+b
def split(n):
    w=(isqrt(8*n+1)-1)//2;b=n-w*(w+1)//2;return w-b,b

def encode(f,env,mult):
    if isinstance(f,str):return int(f) if f.isdecimal() else env[f]
    op,a,b=f;x,y=encode(a,env,mult),encode(b,env,mult)
    return pair(x,y)+1 if op=='A' else mult*pair(x,y)+(3 if op=='E' else 0)

class Evaluate:
    def __init__(self,n,mult=2):
        self.mult=mult;self.n=n;self.codes=[];self.nodes=[];self.term_ids={};self.forms={}
        self.collect_formula(n)
        self.members=[]
        for a,b in self.nodes:
            self.members.append(set() if a is None else self.members[a]|{b})
        m=len(self.nodes);self.equal=[[False]*m for _ in range(m)]
        for cap in range(m):
            for i in range(cap+1):
                j=cap
                ans=all(any(self.equal[k][l] for l in self.members[j]) for k in self.members[i]) and all(any(self.equal[k][l] for k in self.members[i]) for l in self.members[j])
                self.equal[i][j]=self.equal[j][i]=ans
        for code,tag_args in self.forms.items():
            tag,*args=tag_args
            if tag=='const':self.forms[code]=bool(args[0])
            elif tag=='imp':self.forms[code]=(not self.forms[args[0]]) or self.forms[args[1]]
            else:self.forms[code]=self.equal[args[0]][args[1]]
        self.value=self.forms[n]
    def collect_term(self,n):
        if n in self.term_ids:return self.term_ids[n]
        if n==0:args=(None,None)
        else:
            a,b=split(n-1);assert a<n and b<n
            args=(self.collect_term(a),self.collect_term(b))
        self.term_ids[n]=len(self.nodes);self.nodes.append(args);self.codes.append(n)
        return self.term_ids[n]
    def collect_formula(self,n):
        if n in self.forms:return
        if n==0:self.forms[n]=('const',True);return
        if n==1:self.forms[n]=('const',False);return
        if n%self.mult==0:
            a,b=split(n//self.mult);assert a<n and b<n
            self.collect_formula(a);self.collect_formula(b)
            self.forms[n]=('imp',a,b)
        elif n%self.mult==3%self.mult:
            a,b=split((n-3)//self.mult);assert a<n and b<n
            self.forms[n]=('eq',self.collect_term(a),self.collect_term(b))
        else:self.forms[n]=('const',True) # old four-tag unused atoms

@lru_cache(None)
def size(n,mode,mult):
    if mode=='T':
        if n==0:return 0
        a,b=split(n-1);return 1+size(a,'T',mult)+size(b,'T',mult)
    if n in (0,1):return 0
    if n%mult==0:
        a,b=split(n//mult);return 1+size(a,'F',mult)+size(b,'F',mult)
    if n%mult==3%mult:
        a,b=split((n-3)//mult);return 1+size(a,'T',mult)+size(b,'T',mult)
    return 0

cases=0;max_nodes=0;max_formula_bits=0
for mult in (2,4):
    for n in range(513):
        ev=Evaluate(n,mult)
        assert 2**size(n,'F',mult)<=(n+1)**2
        assert all(ev.equal[i][i] for i in range(len(ev.nodes)))
        max_nodes=max(max_nodes,len(ev.nodes));cases+=1
    for a,b,c in product(range(6),repeat=3):
        env=dict(a=a,b=b,c=c)
        for name,f in AXIOMS:
            code=encode(f,env,mult);ev=Evaluate(code,mult)
            assert ev.value,(mult,name,a,b,c)
            assert 2**size(code,'F',mult)<=(code+1)**2
            max_nodes=max(max_nodes,len(ev.nodes));max_formula_bits=max(max_formula_bits,code.bit_length());cases+=1
        diagonal=['E',['A',['A','a','b'],'b'],['A','a','b']]
        assert Evaluate(encode(diagonal,env,mult),mult).value
    # Arbitrary raw formula codes, including 0 alias, goal1 and unused old atoms.
    for a,b in product(range(32),repeat=2):
        assert Evaluate(mult*pair(a,b),mult).value==((not Evaluate(a,mult).value) or Evaluate(b,mult).value)
    assert Evaluate(0,mult).value and not Evaluate(1,mult).value and Evaluate(3,mult).value
# All sixteen Boolean instances of the exact rho8 implication shape.
imp=lambda a,b:not a or b
assert all(imp(imp(imp(c,u),a),imp(imp(a,c),imp(b,c))) for a,b,c,u in product([False,True],repeat=4))
# Uniform syntax-size inequality, including the few tight small cases.
for a,b in product(range(128),repeat=2):
    n=pair(a,b)+1
    assert 2*(n+1)>=3*(a+1)*(b+1)
r={'status':'HF_GROUND_N_EVALUATOR_CHECK_PASS','formula_and_axiom_cases':cases,'raw_implication_pairs':2048,'rho8_boolean_cases':16,'dense_pair_bound_cases':16384,'max_checked_HF_nodes':max_nodes,'max_checked_axiom_formula_bits':max_formula_bits,'term_representation':'Noncanonical topological adjunction DAG, membership rows and extensional equality matrix. No Ackermann encoding.','uniform_bound':'If k counts expanded binary syntax nodes, 2^k <= (n+1)^2. Certificate has O(log^2(n+1)) bits.','accepted_axioms_source_sha256':hashlib.sha256((Q/'prefix-seed-n-source.json').read_bytes()).hexdigest(),'scope':'Executable evaluator and bounded checks supplement the mathematical all-input proof. Not a formal weak-arithmetic theorem or a literal-machine trace proof.'}
(BASE/'hf-ground-n-evaluator.json').write_text(json.dumps(r,indent=2)+'\n')
print(json.dumps(r))
