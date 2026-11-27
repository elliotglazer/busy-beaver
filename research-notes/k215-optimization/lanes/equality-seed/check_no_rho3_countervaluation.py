"""Countervaluation to K214 minus rho3, without giant native numerals."""
import sys
sys.dont_write_bytecode=True
import json,hashlib,itertools
from functools import lru_cache
from math import isqrt
from pathlib import Path
HERE=Path(__file__).resolve().parent
ENC=HERE.parent/'formula-encoding/pa196-backend'
sys.path.insert(0,str(ENC))
import baseline as e
SOURCE=ENC/'pa-round2-0-0-h5swap.json'
expected='cb95a219e1f4fd9fbd620fd1667312ef31975c24457adf23a01c45fa86aee8bb'
assert hashlib.sha256(SOURCE.read_bytes()).hexdigest()==expected
tree=e.s.tree(json.loads(SOURCE.read_text()))
spans=[(503,786),(786,1085),(1085,1381),(1381,1677),(1677,1908),(1908,2258),(2258,4209)]
asts=[]
for lo,hi in spans:
 parsed,_=e.parse(tree,lo,hi)
 assert len(parsed)==1
 asts.append(parsed[0][0])
pair=lambda a,b:(a+b)*(a+b+1)//2+b
def unpair(n):
 s=(isqrt(8*n+1)-1)//2;b=n-s*(s+1)//2;return s-b,b
@lru_cache(None)
def v(n):
 if n==0:return True
 a,b=unpair(n//4);assert a<n and b<n
 tag=n%4
 if tag==0:return not v(a) or v(b)
 if tag==1:return not v(a) # native R is container first
 if tag==2:return v(a)     # native Q is body first
 return True
# Universal schema checking reduces to the three arbitrary parameter values.
def av(f,env):
 if isinstance(f,str):return False if f=='F' else True if f=='Z' else env[f]
 tag,a,b=f
 if tag=='I':return not av(a,env) or av(b,env)
 if tag=='Q':return av(b,env) # parsed Q is binder first
 if tag=='E':return True
 if tag=='R':return not av(a,env) # parsed native membership is container first
 raise AssertionError(tag)
results=[]
for i,ast in enumerate(asts):
 cases=[av(ast,dict(zip('abc',bits))) for bits in itertools.product((False,True),repeat=3)]
 results.append({'source_row':i+1,'span':spans[i],'all_8_boolean_valuations':all(cases),'values':cases})
assert all(r['all_8_boolean_valuations'] for i,r in enumerate(results) if i!=2)
assert not results[2]['all_8_boolean_valuations']
assert v(0) and not v(1)
assert all(v(4*pair(a,b))==(not v(a) or v(b)) for a in range(16) for b in range(16))
assert all(v(4*pair(a,b)+1)==(not v(a)) for a in range(16) for b in range(16))
assert all(v(4*pair(a,b)+2)==v(a) for a in range(16) for b in range(16))
# Explicit fresh target: y=0, a=1, d=2, probe z=3.
M=lambda x,y:4*pair(y,x)+1
assert v(M(2,1)) and not v(M(2,0))
# Q is identity and all outgoing membership rows coincide, so RowEq is true.
target_value=(not v(M(2,1))) or v(M(2,0))
assert not target_value
report={'status':'PASS_EXACT_SOURCE_COUNTERVALUATION_CHECK','source_sha256':expected,
 'valuation':'v0=true; I classical; native R(container,element)=not v(container); Q identity; E true',
 'source_rows':results,'target_parameters':{'a':1,'y':0,'d':2,'probe':3},
 'antecedent_code':M(2,1),'antecedent_value':v(M(2,1)),
 'witness_membership_code':M(2,0),'witness_membership_value':v(M(2,0)),
 'roweq_value':True,'synchronized_witness_value':target_value,
 'zero_true_falsity_one_false':True,
 'scope':'Uniform algebraic proof explained in no-rho3-countervaluation.txt; bounded source checks cover the exact ASTs and reduce each to8 arbitrary Boolean cases. This is a countervaluation to the omitted-row calculus, not a Tarski membership model.'}
(HERE/'no-rho3-countervaluation-result.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(report,indent=2))
