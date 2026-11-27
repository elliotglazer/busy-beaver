"""Read-only independent verifier of the stored QI Hilbert certificate."""
import json
from pathlib import Path
B=Path(__file__).parent

def tree(v): return tuple(tree(x) for x in v) if isinstance(v,list) else v

def I(x,y): return ('I',x,y)
def Q(i,x): return ('Q',i,x)
F=('R',('zero',),('zero',))
def N(x): return I(x,F)
def Ex(i,x): return N(Q(i,N(x)))

def expected_axiom(name,a):
    if name=='K':
        x,y=a; return I(x,I(y,x))
    if name=='S':
        x,y,z=a; return I(I(x,I(y,z)),I(I(x,y),I(x,z)))
    if name=='rho1':
        i,b=a; return Ex(i,('E',i,b))
    if name=='rho2':
        i,x,y=a; return I(Q(i,I(x,y)),I(Q(i,x),Q(i,y)))
    if name=='rho6':
        i,x=a; return I(Ex(i,Q(i,x)),x)
    if name=='QI':
        i,x=a; return I(Q(i,x),Q(i,Q(i,x)))
    raise AssertionError('Unexpected primitive: '+name)

def verify(cert,expected):
    fs=[]
    for n in cert['nodes']:
        f=tree(n['formula']); p=n['parents']; a=tree(n['args']); r=n['rule']
        assert n['open']==[]
        assert all(type(k)==int and 0<=k<len(fs) for k in p)
        if r=='mp':
            assert len(p)==2 and fs[p[0]]==I(fs[p[1]],f)
        elif r=='gen':
            assert len(p)==1 and len(a)==1 and f==Q(a[0],fs[p[0]])
        else:
            assert not p and f==expected_axiom(r,a)
        fs.append(f)
    assert set(cert['outputs'])==set(expected)
    for name,target in expected.items():
        k=cert['outputs'][name]
        assert type(k)==int and 0<=k<len(fs) and fs[k]==target

i=('parameter','i'); A=('parameter','A'); q=Q(i,A)
goals={'quantified_stability':I(N(N(q)),q),'universal_elimination':I(q,A)}
cert=json.loads((B/'qi-certificate.json').read_text())
verify(cert,goals)
bad=dict(goals); bad['quantified_stability']=I(q,N(q))
try: verify(cert,bad)
except AssertionError: rejected=True
else: raise AssertionError('Altered final goal passed')
print(json.dumps({'status':'PASS_STORED_QI_CERTIFICATE','nodes':len(cert['nodes']),'altered_final_rejected':rejected,'axioms':sorted({n['rule'] for n in cert['nodes']}-{'mp','gen'})}))
