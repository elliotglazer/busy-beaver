"""Concrete model checks for PRA12 minus left-operand C congruence (row8)."""
from pathlib import Path
from math import isqrt
from dataclasses import dataclass
import json,hashlib,itertools
H=Path(__file__).resolve().parent
@dataclass(frozen=True)
class F:
 name:str
 fn:object
 def __call__(self,x):return self.fn(x)
def pair(a,b):return(a+b)*(a+b+1)//2+b
def unpair(n):
 w=(isqrt(8*n+1)-1)//2;b=n-w*(w+1)//2;return w-b,b
Z=F('Z',lambda x:0);S=F('S',lambda x:x+1)
L=F('L',lambda x:unpair(x)[0]);R=F('R',lambda x:unpair(x)[1])
def C(a,b):return F('C',lambda x:a(b(x)))
def P(a,b):
 k=pair(a(0),b(0));return F('P',lambda x:k)
def It(a,b):
 x=a(0);y=b(x);return F('It',lambda n:x if n==0 else y if n==1 else 0)
def E(a,b):return a(0)==b(0)
def interp(f,env):
 if isinstance(f,str):return {'0':Z,'1':S,'5':L,'9':R,**env}[f]
 op,a,b=f;a,b=interp(a,env),interp(b,env)
 return {'C':C,'P':P,'R':It,'E':E,'I':lambda a,b:not a or b}[op](a,b)

def main():
 axes=json.loads((H/'pra-iter12-axioms.json').read_text());assert len(axes)==12
 fs=[Z,S,L,R,F('id',lambda x:x),F('const2',lambda x:2),F('square',lambda x:x*x),P(S,L),It(S,S),C(S,S)]
 hits=[0]*12
 for abc in itertools.product(fs,repeat=3):
  env=dict(zip(('a','b','c'),abc))
  for j,(_,f)in enumerate(axes):
   ok=interp(f,env)
   if j!=8:assert ok,(j,[g.name for g in abc])
   if not ok:hits[j]+=1
 assert not interp(axes[8][1],{'a':Z,'b':L,'c':S})
 identity=P(L,R);base=P(Z,identity);step=P(C(S,L),R)
 assert [identity(i)for i in range(8)]==[0]*8
 assert [base(i)for i in range(8)]==[0]*8
 assert [step(i)for i in range(8)]==[1]*8
 # The original right-identity holds at0 but fails after postcomposition.
 assert E(C(S,identity),S)
 assert not E(C(C(S,identity),S),C(S,S))
 # A quotient preserving E and constants has L=R=Z but S!=Z.
 assert E(L,Z)and E(R,Z)and not E(S,Z)
 out={'status':'EXPLICIT_MODEL_AND_BOUNDED_ROW_CHECKS','semantics':'Unary elementary functions; E is equality at0; C ordinary composition; P constant pair of values at0; It has only values at0 and1','universal_proof':'pra-one-sided-congruence-obstruction.txt','bounded_assignments':len(fs)**3,'bounded_row_checks':12*len(fs)**3,'failed_row_counts':hits,'deleted_row':8,'counterexample_terms':{'a':'Z','b':'L','c':'S'},'counterexample_values':[C(Z,S)(0),C(L,S)(0)],'observational_right_identity_failure_values':[C(C(S,identity),S)(0),C(S,S)(0)],'scope':'Universal model verification is the accompanying symbolic argument. These finite checks detect transcription errors; they are not a proof-search or kernel certificate. No source change or state-count claim.'}
 raw=(json.dumps(out,indent=2)+'\n').encode();(H/'pra-one-sided-congruence-obstruction.json').write_bytes(raw);print(raw.decode())
if __name__=='__main__':main()
