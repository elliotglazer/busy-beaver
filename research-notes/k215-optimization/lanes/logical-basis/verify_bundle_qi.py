"""Independent stored-certificate check for QI folded into K's exact bundle."""
import json,hashlib
from pathlib import Path
B=Path(__file__).parent

def tree(v):return tuple(map(tree,v)) if isinstance(v,list) else v
I=lambda x,y:('I',x,y)
Q=lambda i,x:('Q',i,x)
R=lambda i,j:('R',i,j)
Z=('zero',);F=R(Z,Z)
N=lambda x:I(x,F)
Ex=lambda i,x:N(Q(i,N(x)))

def req(b,k,m):return Q(b,I(m,N(Q(b,I(m,N(R(b,k)))))))
def clos(a,b,k,m):return Q(b,I(R(b,k),N(Q(a,I(m,N(Q(a,I(Q(k,I(R(k,a),R(k,b))),req(b,k,m)))))))))
def nks(a,b,c):return Q(c,I(clos(a,b,c,c),N(req(b,c,c))))

def ax(name,args):
 if name=='K':
  x,y=args;return I(x,I(y,x))
 if name=='S':
  x,y,z=args;return I(I(x,I(y,z)),I(I(x,y),I(x,z)))
 if name=='rho1':
  i,b=args;return Ex(i,('E',i,b))
 if name=='rho2':
  i,x,y=args;return I(Q(i,I(x,y)),I(Q(i,x),Q(i,y)))
 if name=='rho6':
  i,x=args;return I(Ex(i,Q(i,x)),x)
 if name=='BundleQI':
  a,b,c=args;assert c==('max_plus_one',a,b)
  qi=I(Q(a,b),Q(a,Q(a,b)))
  v=I(R(a,b),Q(c,R(a,b)))
  return N(I(qi,I(v,nks(a,b,c))))
 raise AssertionError('Unpermitted rule '+name)

def check(cert,goal):
 fs=[]
 for n in cert['nodes']:
  f=tree(n['formula']);ps=n['parents'];args=tree(n['args']);r=n['rule']
  assert n['open']==[] and all(type(p)==int and 0<=p<len(fs) for p in ps)
  if r=='mp':assert len(ps)==2 and fs[ps[0]]==I(fs[ps[1]],f)
  elif r=='gen':assert len(ps)==1 and len(args)==1 and f==Q(args[0],fs[ps[0]])
  else:assert not ps and f==ax(r,args)
  fs.append(f)
 assert set(cert['outputs'])=={'quantified_stability'}
 k=cert['outputs']['quantified_stability'];assert type(k)==int and 0<=k<len(fs) and fs[k]==goal

data=(B/'bundle-qi-certificate.json').read_bytes();cert=json.loads(data)
i=('parameter','i');a=('parameter','A');qa=Q(i,a)
check(cert,I(N(N(qa)),qa))
try:check(cert,I(qa,N(qa)))
except AssertionError:rejected=True
else:raise AssertionError('Changed conclusion accepted')
result={'status':'PASS_STORED_BUNDLED_QI_CERTIFICATE','nodes':len(cert['nodes']),'bytes':len(data),'certificate_sha256':hashlib.sha256(data).hexdigest(),'altered_final_rejected':rejected,'axioms':sorted({n['rule'] for n in cert['nodes']}-{'mp','gen'}),'closed_generalization_only':True,'freshness_witness':'c=max(i,A)+1','scope':'Exact old nks; folded QI, no standalone QI or QS. Schematic Hilbert validation, not Lean/Rocq kernel proof.'}
(B/'bundle-qi-check.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result))
