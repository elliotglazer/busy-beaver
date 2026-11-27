"""Small named-formula/annotation specification; not register-machine code."""
from functools import lru_cache
from itertools import product
from math import isqrt
from pathlib import Path
import json

B=('bot',); T=('top',)
I=lambda a,b:('imp',a,b)
R=lambda a,b:('rel',a,b)
Q=lambda x,a:('all',x,a)
def pair(a,b):return (a+b)*(a+b+1)//2+b
def unpair(n):
 k=(isqrt(8*n+1)-1)//2;b=n-k*(k+1)//2
 return k-b,b

def encode(a):
 """Return current PA code, low-bit-first ambiguity mask, and bit count."""
 op=a[0]
 if op=='bot':return 1,0,1
 if op=='top':return 0,0,0
 if op=='rel':
  if a[1:]==(0,0):return 1,1,1
  return 4*pair(a[2],a[1])+1,0,0
 if op=='all':
  n,m,k=encode(a[2]);return 4*pair(n,a[1])+2,m,k
 n,m,k=encode(a[1]);v,w,l=encode(a[2])
 return 4*pair(n,v),m+(w<<k),k+l

def decode(n,mask):
 if n==0:return T,mask
 if n==1:return (R(0,0) if mask&1 else B),mask>>1
 x,y=unpair(n//4);r=n%4
 if r==1:return R(y,x),mask
 if r==3:return T,mask # Equality is absent; reserved raw tags denote truth.
 a,mask=decode(x,mask)
 if r==2:return Q(y,a),mask
 b,mask=decode(y,mask)
 return I(a,b),mask

@lru_cache(None)
def free(a):
 if a[0] in ('bot','top'):return frozenset()
 if a[0]=='rel':return frozenset(a[1:])
 if a[0]=='imp':return free(a[1])|free(a[2])
 return free(a[2])-{a[1]}

def substitute(a,x,y):
 """Exact free-for substitution, returning None for a capturing instance."""
 if a[0] in ('bot','top'):return a
 if a[0]=='rel':return R(*(y if n==x else n for n in a[1:]))
 if a[0]=='imp':
  l,r=substitute(a[1],x,y),substitute(a[2],x,y)
  return None if l is None or r is None else I(l,r)
 k,b=a[1:]
 if k==x:return a
 if k==y and x in free(b):return None
 c=substitute(b,x,y)
 return None if c is None else Q(k,c)

def sat(a,relation,env):
 op=a[0]
 if op=='bot':return False
 if op=='top':return True
 if op=='rel':return bool(relation&(1<<(2*env[a[1]]+env[a[2]])))
 if op=='imp':return not sat(a[1],relation,env) or sat(a[2],relation,env)
 for v in (0,1):
  nextenv=list(env);nextenv[a[1]]=v
  if not sat(a[2],relation,tuple(nextenv)):return False
 return True

def main():
 fs=[B,T,R(0,0),R(0,1),R(2,1),I(R(0,0),B),Q(0,I(R(0,0),B)),
     Q(1,R(0,1)),Q(2,Q(1,I(R(0,2),R(1,0)))),
     I(Q(1,R(0,1)),Q(0,R(2,0))),I(T,T)]
 semantic=0;capture=0
 for a in fs:
  code,mask,_=encode(a);decoded,remaining=decode(code,mask);assert remaining==0
  for x,y in product(range(3),repeat=2):
   sub=substitute(a,x,y)
   if sub is None:capture+=1;continue
   for relation in (0,2,4,6):
    for env in product((0,1),repeat=3):
     altered=list(env);altered[x]=env[y]
     assert sat(sub,relation,env)==sat(a,relation,tuple(altered))
     assert sat(decoded,relation,env)==sat(a,relation,env)
     if x not in free(a):assert sat(a,relation,env)==sat(Q(x,a),relation,env)
     semantic+=1
 # This exact occurrence annotation is what a plain raw-code walk loses.
 a=I(R(0,0),B);code,mask,bits=encode(a)
 assert (code,mask,bits)==(16,1,2)
 decoded,_=decode(code,mask)
 actual=substitute(decoded,0,1)
 assert actual==I(R(1,1),B)
 frozen,_=decode(code,0);both_atoms,_=decode(code,3)
 assert substitute(frozen,0,1)!=actual and substitute(both_atoms,0,1)!=actual
 assert substitute(Q(1,R(0,1)),0,1) is None
 report={'status':'PASS_NAMED_SUBSTITUTION_AND_ANNOTATION_SPEC_CHECKS',
  'semantic_checks':semantic,'capturing_instances_rejected':capture,
  'irreflexivity_source_code':code,'source_mask':mask,'source_mask_bits':bits,
  'irreflexivity_instance_j1_code':encode(actual)[0],
  'uniform_freeze_and_uniform_rename_both_fail_exact_instance':True,
  'machine_source_implemented':False,'kernel_checked':False}
 (Path(__file__).parent/'equality-free-substitution-check.json').write_text(json.dumps(report,indent=2)+'\n')
 print(json.dumps(report))

if __name__=='__main__':main()
