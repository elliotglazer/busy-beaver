"""Bounded reference checker for local, proof-carrying FO substitution."""
from pathlib import Path
from functools import lru_cache
import json,itertools
H=Path(__file__).resolve().parent
F=('F',)
def R(a,b):return ('R',a,b)
def I(a,b):return ('I',a,b)
def Q(x,a):return ('Q',x,a)
@lru_cache(None)
def fv(a):
 if a[0]=='F':return frozenset()
 if a[0]=='R':return frozenset(a[1:])
 if a[0]=='I':return fv(a[1])|fv(a[2])
 if a[0]=='Q':return fv(a[2])-{a[1]}
 raise ValueError(a)
def V(x,a):return ('V',x,a)
def S(x,y,a,b):return ('S',x,y,a,b)
def O(a):return ('object',a)
def rule(k,args,ps):
 if k=='VF':
  x,=args;assert not ps;return V(x,F)
 if k=='VR':
  x,a,b=args;assert x!=a and x!=b and not ps;return V(x,R(a,b))
 if k=='VI':
  x,a,b=args;assert ps==[V(x,a),V(x,b)];return V(x,I(a,b))
 if k=='VQ0':
  x,a=args;assert not ps;return V(x,Q(x,a))
 if k=='VQ':
  x,z,a=args;assert ps==[V(x,a)];return V(x,Q(z,a))
 if k=='SI':
  x,y,a=args;assert ps==[V(x,a)];return S(x,y,a,a)
 if k=='SR2':
  x,y=args;assert not ps;return S(x,y,R(x,x),R(y,y))
 if k=='SRL':
  x,y,b=args;assert b!=x and not ps;return S(x,y,R(x,b),R(y,b))
 if k=='SRR':
  x,y,a=args;assert a!=x and not ps;return S(x,y,R(a,x),R(a,y))
 if k=='SI2':
  x,y,a,aa,b,bb=args;assert ps==[S(x,y,a,aa),S(x,y,b,bb)];return S(x,y,I(a,b),I(aa,bb))
 if k=='SQ':
  x,y,z,a,b=args;assert z!=x and z!=y and ps==[S(x,y,a,b)];return S(x,y,Q(z,a),Q(z,b))
 if k=='UV':
  x,a=args;assert ps==[V(x,a)];return O(I(a,Q(x,a)))
 if k=='US':
  x,y,a,b=args;assert ps==[S(x,y,a,b)];return O(I(Q(x,a),b))
 raise ValueError(k)
class Proof:
 def __init__(self):self.rows=[];self.values=[];self.memo={}
 def emit(self,k,args,refs=()):
  val=rule(k,args,[self.values[j]for j in refs]);key=(k,args,tuple(refs))
  if key in self.memo:return self.memo[key]
  i=len(self.rows);self.rows.append((k,args,tuple(refs)));self.values.append(val);self.memo[key]=i;return i
 def vac(self,x,a):
  assert x not in fv(a)
  k=a[0]
  if k=='F':return self.emit('VF',(x,))
  if k=='R':return self.emit('VR',(x,a[1],a[2]))
  if k=='I':return self.emit('VI',(x,a[1],a[2]),(self.vac(x,a[1]),self.vac(x,a[2])))
  if k=='Q' and a[1]==x:return self.emit('VQ0',(x,a[2]))
  if k=='Q':return self.emit('VQ',(x,a[1],a[2]),(self.vac(x,a[2]),))
  raise ValueError(a)
 def sub(self,x,y,a):
  if x not in fv(a):return a,self.emit('SI',(x,y,a),(self.vac(x,a),))
  k=a[0]
  if k=='R':
   l,r=a[1:]
   if l==r==x:return R(y,y),self.emit('SR2',(x,y))
   if l==x:return R(y,r),self.emit('SRL',(x,y,r))
   return R(l,y),self.emit('SRR',(x,y,l))
  if k=='I':
   b,ib=self.sub(x,y,a[1]);c,ic=self.sub(x,y,a[2])
   return I(b,c),self.emit('SI2',(x,y,a[1],b,a[2],c),(ib,ic))
  if k=='Q':
   z=a[1]
   if z==y:raise ValueError('capture')
   b,ib=self.sub(x,y,a[2]);return Q(z,b),self.emit('SQ',(x,y,z,a[2],b),(ib,))
  raise ValueError(a)
def replay(rows):
 vals=[]
 for i,(k,args,refs) in enumerate(rows):
  assert all(0<=j<i for j in refs);vals.append(rule(k,args,[vals[j]for j in refs]))
 return vals

def countermodel():
 imp=lambda a,b:not a or b
 for a,b,c,u in itertools.product((False,True),repeat=4):
  # All quantifiers are identity; F is false.
  assert imp(imp(imp(a,False),False),a) # h1
  assert imp(a,a) # h2, atomic vacuity, and same-label T
  assert imp(a,imp(imp(a,b),b)) # h6
  assert imp(imp(imp(c,u),a),imp(imp(a,c),imp(b,c))) # rho8
 # forall x R(x,x) -> R(y,y), with distinct x,y and independent atoms.
 assert not imp(True,False)
 return True

def main():
 p=Proof();a=I(Q(2,I(R(0,2),F)),R(1,0));b,si=p.sub(0,3,a)
 wanted=I(Q(2,I(R(3,2),F)),R(1,3));assert b==wanted
 endpoint=p.emit('US',(0,3,a,b),(si,))
 vi=p.vac(4,a);p.emit('UV',(4,a),(vi,))
 assert replay(p.rows)==p.values
 bad=0
 for thunk in (lambda:Proof().sub(0,2,a),lambda:Proof().vac(0,a),lambda:rule('US',(0,3,a,R(9,9)),[p.values[si]]),lambda:rule('SQ',(0,2,2,R(0,1),R(2,1)),[S(0,2,R(0,1),R(2,1))])):
  try:thunk()
  except(AssertionError,ValueError):bad+=1
 assert bad==4
 # The binder-equals-source case works without entering the bound body.
 q=Proof();unchanged=Q(0,R(0,1));bb,j=q.sub(0,1,unchanged);assert bb==unchanged
 assert replay(q.rows)==q.values
 out={'status':'LOCAL_SUBSTITUTION_REFERENCE_CHECK_PASS','rule_families':13,
  'rows':len(p.rows),'endpoint':p.values[endpoint],'changed_rule_negative_controls':bad,
  'binder_shadowing_rows':len(q.rows),'deletion_only_countermodel':countermodel(),
  'scope':'Abstract equality-free AST reference checker only. No native numerical alias binding, emitter or machine implementation.'}
 (H/'local-substitution-example.json').write_text(json.dumps({'rows':p.rows,'result':out},indent=2)+'\n')
 print(json.dumps(out))
if __name__=='__main__':main()
