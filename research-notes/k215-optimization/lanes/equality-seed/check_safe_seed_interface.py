"""Exact symbolic environment and named-code identities for safe K semantics."""
from pathlib import Path
import json
from check_pa196_calibration import A,I,N,pcore,pclos,preq
H=Path(__file__).resolve().parent
# a,b,c are pairwise distinct VARIABLE LABELS. x,y,z,u,w,C are arbitrary VALUES.
def get(updates,label):
 for key,value in reversed(updates):
  if label==key:return value
 return ('env',label)
def same_off_c(left,right):
 # These exhaust all label classes under the three distinctness hypotheses.
 for label in ['a','b','other']:
  assert get(left,label)==get(right,label),(label,left,right)
 return True
checks={}
checks['root_matrix']=same_off_c([('c','C'),('b','y')],[('a',('env','a')),('b','y')])
checks['range_matrix']=same_off_c([('c','C'),('b','y'),('a','x')],[('a','x'),('b','y')])
checks['nested_request_matrix']=same_off_c([('c','C'),('b','y'),('a','x'),('a','u'),('b','z')],[('a','u'),('b','z')])
checks['nested_request_outer_matrix']=same_off_c([('c','C'),('b','y'),('a','x'),('a','u'),('b','v')],[('a','u'),('b','v')])
subenv=[('c','C'),('b','y'),('a','x'),('a','u'),('c','w')]
assert (get(subenv,'c'),get(subenv,'a'),get(subenv,'b'))==('w','u','y')
checks['subset_shadows_only_private_label']=True
assert get([('c','C'),('b','z')],'c')=='C'
checks['container_survives_output_update']=True
# Named formula has ordinary member-first membership; encoding uses PA container-first.
M=lambda x,y:('rel',x,y)
Q=lambda i,p:('all',i,p)
Imp=lambda p,q:('imp',p,q)
Bot=('bot',)
Neg=lambda p:Imp(p,Bot)
Matrix=('matrix',)
def sr(b,c,m):return Q(b,Imp(Q(b,Imp(M(b,c),m)),m))
def sc(a,b,c,m):
 sub=Q(c,Imp(M(c,a),M(c,b)))
 return Q(b,Imp(M(b,c),Neg(Q(a,Imp(Q(a,Imp(sub,sr(b,c,m))),m)))))
def kernel(a,b,c,m):return Neg(Q(c,Imp(sc(a,b,c,m),Neg(sr(b,c,m)))))
def enc(p,mc):
 k=p[0]
 if k=='bot':return 1
 if k=='matrix':return mc
 if k=='rel':return ('wel',p[2],p[1])
 if k=='all':return A(p[1],enc(p[2],mc))
 if k=='imp':return I(enc(p[1],mc),enc(p[2],mc))
 raise AssertionError(k)
def eqfree(p):
 if p[0] in ['bot','matrix','rel']:return True
 if p[0]=='all':return eqfree(p[2])
 return p[0]=='imp' and eqfree(p[1]) and eqfree(p[2])
f=kernel('a','b','c',Matrix)
expected=N(A('c',I(pclos('a','b','c','matrix_code'),N(preq('b','c','matrix_code')))))
assert enc(f,'matrix_code')==expected
assert enc(f,'c')==N(pcore('a','b','c'))
assert eqfree(f)
checks['arbitrary_matrix_code_identity']=True
checks['literal_raw_code_identity']=True
checks['projected_named_kernel_equality_free']=True
# Negative controls: dropping the outer input update is wrong, and c=a breaks the proof.
try:same_off_c([('c','C'),('b','y'),('a','x')],[('b','y')])
except AssertionError:checks['wrong_environment_rejected']=True
else:raise AssertionError('negative control accepted')
report={'status':'pass','checks':checks,'scope':'Finite symbolic identity verification over arbitrary values, using exhaustive variable-label classes a,b,c,other. Pairwise distinct labels and matrix invariance off c are explicit premises; no finite value sampling.'}
(H/'safe-seed-interface-result.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report,indent=2))
