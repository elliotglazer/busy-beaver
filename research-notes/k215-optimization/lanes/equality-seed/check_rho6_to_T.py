"""Exact native countervaluation to literal rho6 recovery after replacing it by T."""
import sys,json,hashlib,itertools
from pathlib import Path
from functools import lru_cache
from math import isqrt
sys.dont_write_bytecode=True
HERE=Path(__file__).parent
ENC=HERE.parent/'formula-encoding/pa196-backend';sys.path.insert(0,str(ENC))
import baseline as e
src=ENC/'pa-round2-0-0-h5swap.json'
assert hashlib.sha256(src.read_bytes()).hexdigest()=='cb95a219e1f4fd9fbd620fd1667312ef31975c24457adf23a01c45fa86aee8bb'
tree=e.s.tree(json.loads(src.read_text()))
spans=[(503,786),(786,1085),(1085,1381),(1381,1677),(1677,1908),(1908,2258),(2258,4209)]
asts=[e.parse(tree,*s)[0][0][0] for s in spans]
def pair(a,b):return (a+b)*(a+b+1)//2+b
def fields(n):
    t=(isqrt(8*n+1)-1)//2;b=n-t*(t+1)//2;return t-b,b
@lru_cache(None)
def val(n):
    if n==0:return True
    a,b=fields(n//4);assert a<n and b<n
    if n%4==0:return not val(a) or val(b)
    if n%4==1:return True
    if n%4==2:return val(a)
    return False
def av(f,env):
    if isinstance(f,str):return True if f in ('F','Z') else env[f]
    op,a,b=f
    if op=='I':return not av(a,env) or av(b,env)
    if op=='Q':return av(b,env)
    if op=='R':return True
    if op=='E':return False
    raise AssertionError(op)
rows=[]
for i,f in enumerate(asts):
    vs=[av(f,dict(zip('abc',bits))) for bits in itertools.product([False,True],repeat=3)]
    rows.append({'row':i+1,'span':spans[i],'all_true':all(vs),'values':vs})
assert not rows[0]['all_true'] and all(r['all_true'] for r in rows[1:])
I=lambda a,b:4*pair(a,b)
Q=lambda i,a:4*pair(a,i)+2
N=lambda a:I(a,1)
Ex=lambda i,a:N(Q(i,N(a)))
assert val(0) and val(1) and not val(3)
assert all(val(I(Q(i,a),a)) for i in range(6) for a in range(16))
old=I(Ex(0,Q(0,3)),3)
assert not val(old) and not val(I(1,3))
result={'status':'LITERAL_RHO6_NODERIVATION_COUNTERVALUATION','native_valuation':'I classical, every Q identity, every M true, every E false, zero true','source_sha256':hashlib.sha256(src.read_bytes()).hexdigest(),'source_rows':rows,'rho6_counterexample':old,'formula_argument':3,'binder':0,'EFQ_counterexample':I(1,3),'F_value':True,'scope':'Refutes literal recovery of rho6 and explosion only. F is true, so this does NOT refute finite refutation preservation or NN_F(rho6).'}
(HERE/'rho6-to-T-countervaluation.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({k:v for k,v in result.items()if k!='source_rows'}))
