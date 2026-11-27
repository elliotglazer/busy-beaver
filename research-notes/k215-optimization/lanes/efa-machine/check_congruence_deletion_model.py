"""Bounded checks of the explicit frozen20-minus-row16 model, not a prover."""
from hashlib import sha256
from itertools import product
from math import isqrt
from pathlib import Path
import json

HERE=Path(__file__).resolve().parent
PIN='9382ec822c32c5d447a709c19b94a8de19710e19d70fabc7d3b10e32f4836917'

def pair(a,b): return (a+b)*(a+b+1)//2+b
def unpair(n):
    k=(isqrt(8*n+1)-1)//2
    b=n-k*(k+1)//2
    return k-b,b
def compose(f,g): return lambda n:f(g(n))
def frozen_pair(f,g):
    v=pair(f(0),g(0))
    return lambda n:v
def truncated_sum(f,g):
    a,b=f(0),g(0)
    return lambda n:a if n==0 else a+b if n==1 else 0

Z=lambda n:0
S=lambda n:n+1
L=lambda n:unpair(n)[0]
R=lambda n:unpair(n)[1]
ADD=lambda n:sum(unpair(n))
SUB=lambda n:max(0,unpair(n)[0]-unpair(n)[1])
BAD_EXP=lambda n:1 if n==0 else 2 if n==1 else 0
CONSTANTS={'0':Z,'1':S,'5':L,'9':R,'13':ADD,'17':SUB,'21':BAD_EXP}

def term(ast,env):
    if isinstance(ast,str): return env[ast] if ast in env else CONSTANTS[ast]
    tag,a,b=ast
    f,g=term(a,env),term(b,env)
    return {'C':compose,'P':frozen_pair,'BR':truncated_sum}[tag](f,g)

def formula(ast,env):
    tag,a,b=ast
    if tag=='E': return term(a,env)(0)==term(b,env)(0)
    assert tag=='I'
    return not formula(a,env) or formula(b,env)

def main():
    path=HERE/'efa-sum-formulas.json'
    assert sha256(path.read_bytes()).hexdigest()==PIN
    rows=json.loads(path.read_text())
    assert len(rows)==20
    tests=[Z,S,L,R,lambda n:n,lambda n:2*n,lambda n:n*n,
           lambda n:1,lambda n:2,lambda n:3]
    count=0
    for a,b,c in product(tests,repeat=3):
        env={'a':a,'b':b,'c':c}
        for i,row in enumerate(rows):
            if i!=16:
                assert formula(row,env),(i,a(0),b(0),c(0))
                count+=1
    witness={'a':Z,'b':L,'c':S}
    assert not formula(rows[16],witness)
    assert Z(0)==L(0) and compose(Z,S)(0)!=compose(L,S)(0)
    identity=frozen_pair(L,R)
    assert identity(0)==0 and identity(1)==0
    assert compose(L,identity)(1)!=L(1)
    # The ordinary numerical quotient by equality at0 has all natural numbers
    # as classes, but its chosen exp violates exp(S1)=exp1+exp1.
    assert BAD_EXP(2)!=BAD_EXP(1)+BAD_EXP(1)
    assert not formula(['E','0',['C','1','0']],{})
    report={
      'status':'PASS_BOUNDED_CHECKS_OF_EXPLICIT_UNIVERSAL_COUNTERMODEL',
      'schema_pin':PIN,'deleted_row_zero_based':16,
      'remaining_row_instance_checks':count,
      'witness':'a=Z,b=L,c=S; Z(0)=L(0)=0, Z(S(0))=0, L(S(0))=1',
      'full_universal_argument':'congruence-deletion-analysis.txt',
      'frozen20_modified':False,'weakened_theory_proved_nonequiconsistent':False,
      'meaning':'Row16 is not derivable from the other19; the existing quotient and all-right-context repairs fail in this model.'}
    (HERE/'congruence-deletion-model.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report))

if __name__=='__main__':main()
