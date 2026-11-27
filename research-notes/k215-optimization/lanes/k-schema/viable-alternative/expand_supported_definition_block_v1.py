"""Deterministic positive R-only expansion of the initial supported-relation block.
Definition construction only. No P/U/cardinal D/J/EqD claim.
"""
from pathlib import Path
from functools import lru_cache
import json,hashlib,time

class Limit(Exception):pass
class Expander:
 def __init__(self,free_labels,domain_parameter=1,probe=4096,node_cap=25000,depth_cap=128,seconds=3):
  self.free=frozenset(free_labels)|{domain_parameter}
  if not self.free or any(type(x)is not int or x<=0 for x in self.free):raise ValueError('positive free labels required')
  if probe<=max(self.free):raise ValueError('probe must exceed all free labels')
  self.a=domain_parameter;self.probe=probe;self.floor=max(self.free)+1
  self.terms=[];self.pool={};self.stack=[];self.cache={};self.node_cap=node_cap;self.depth_cap=depth_cap;self.deadline=time.monotonic()+seconds
  self.F=self.node('NUM',1)
 def node(self,*t):
  if time.monotonic()>self.deadline:raise Limit('time')
  if t not in self.pool:
   if len(self.terms)>=self.node_cap:raise Limit('nodes')
   self.pool[t]=len(self.terms);self.terms.append(list(t))
  return self.pool[t]
 def label(self,x):
  if x not in self.free and x not in self.stack:raise ValueError('unscoped variable')
  if x==self.probe:raise ValueError('probe capture')
  return self.node('NUM',x)
 def I(self,a,b):return self.node('I',a,b)
 def N(self,a):return self.I(a,self.F)
 def And(self,a,b):return self.N(self.I(a,self.N(b)))
 def Or(self,a,b):return self.I(self.N(a),b)
 def Iff(self,a,b):return self.And(self.I(a,b),self.I(b,a))
 def R(self,x,y):return self.node('R',self.label(x),self.label(y))
 def Q(self,x,a):return self.node('Q',self.label(x),a)
 def raw_bound(self,body,exists=False):
  x=self.floor+len(self.stack)
  if len(self.stack)>=self.depth_cap or x>=self.probe:raise Limit('binder depth/probe')
  self.stack.append(x)
  try:
   a=body(x);return self.N(self.Q(x,self.N(a))) if exists else self.Q(x,a)
  finally:self.stack.pop()
 def AllD(self,body):return self.raw_bound(lambda x:self.I(self.D(x),body(x)))
 def ExD(self,body):return self.raw_bound(lambda x:self.And(self.D(x),body(x)),True)
 def rel(self,p):
  if not isinstance(p,tuple) or len(p)!=2:raise ValueError('relation needs row and support')
  for x in p:self.label(x)
  return p
 def memo(self,name,args,body):
  key=(name,args,len(self.stack))
  if key not in self.cache:self.cache[key]=body()
  return self.cache[key]
 def D(self,x):
  self.label(x)
  return self.memo('D',(x,),lambda:self.raw_bound(lambda w:self.I(self.R(self.a,w),self.R(x,w))))
 def Nb(self,x,y):
  self.label(x);self.label(y)
  def body():
   # The one reserved probe is bound only inside the two neighborhood halves.
   pr=self.node('NUM',self.probe);xx=self.label(x);yy=self.label(y)
   first=self.Iff(self.node('R',xx,pr),self.node('R',yy,pr))
   second=self.Iff(self.node('R',pr,xx),self.node('R',pr,yy))
   return self.And(self.node('Q',pr,first),self.node('Q',pr,second))
  return self.memo('Nb',(x,y),body)
 def Sing(self,x,z):
  self.label(x);self.label(z)
  return self.memo('Sing',(x,z),lambda:self.AllD(lambda k:self.Iff(self.R(z,k),self.Nb(k,x))))
 def Dbl(self,x,y,z):
  for a in (x,y,z):self.label(a)
  return self.memo('Dbl',(x,y,z),lambda:self.AllD(lambda k:self.Iff(self.R(z,k),self.Or(self.Nb(k,x),self.Nb(k,y)))))
 def Pair(self,x,y,p):
  for a in (x,y,p):self.label(a)
  return self.memo('Pair',(x,y,p),lambda:self.ExD(lambda s:self.ExD(lambda t:self.And(self.Sing(x,s),self.And(self.Dbl(x,y,t),self.Dbl(s,t,p))))))
 def App(self,A,x,y):
  self.rel(A);self.label(x);self.label(y)
  return self.memo('App',(A,x,y),lambda:self.ExD(lambda p:self.And(self.R(A[0],p),self.Pair(x,y,p))))
 def Well(self,A):
  self.rel(A)
  return self.memo('Well',(A,),lambda:self.AllD(lambda p:self.AllD(lambda x:self.AllD(lambda y:self.I(self.And(self.R(A[0],p),self.Pair(x,y,p)),self.And(self.R(A[1],x),self.R(A[1],y)))))))
 def RelGuard(self,A):
  self.rel(A)
  return self.And(self.D(A[0]),self.And(self.D(A[1]),self.Well(A)))
 def AllRel(self,body):
  return self.AllD(lambda r:self.AllD(lambda c:self.I(self.Well((r,c)),body((r,c)))))
 def ExRel(self,body):
  return self.ExD(lambda r:self.ExD(lambda c:self.And(self.Well((r,c)),body((r,c)))))
 def EqRel(self,A,B):
  self.rel(A);self.rel(B)
  return self.memo('EqRel',(A,B),lambda:self.AllD(lambda x:self.AllD(lambda y:self.Iff(self.App(A,x,y),self.App(B,x,y)))))
 def Subset(self,A,B):
  self.rel(A);self.rel(B)
  return self.memo('Subset',(A,B),lambda:self.AllD(lambda x:self.AllD(lambda y:self.I(self.App(A,x,y),self.App(B,x,y)))))
 def NoApp(self,A):
  self.rel(A)
  return self.memo('NoApp',(A,),lambda:self.AllD(lambda x:self.AllD(lambda y:self.N(self.App(A,x,y)))))
 def EmptyObject(self,x):
  self.label(x)
  return self.memo('EmptyObject',(x,),lambda:self.AllD(lambda p:self.N(self.R(x,p))))
 def Class(self,A):
  self.rel(A)
  return self.memo('Class',(A,),lambda:self.AllD(lambda x:self.AllD(lambda y:self.I(self.App(A,x,y),self.Nb(x,y)))))
 def EmptyClass(self,A):
  self.rel(A)
  return self.memo('EmptyClass',(A,),lambda:self.AllD(lambda x:self.N(self.App(A,x,x))))
 def Fun(self,F,X,Y):
  for A in (F,X,Y):self.rel(A)
  def body():
   ran=self.AllD(lambda x:self.AllD(lambda y:self.I(self.App(F,x,y),self.And(self.App(X,x,x),self.App(Y,y,y)))))
   total=self.AllD(lambda x:self.I(self.App(X,x,x),self.ExD(lambda y:self.And(self.App(F,x,y),self.AllD(lambda z:self.I(self.App(F,x,z),self.Nb(z,y)))))))
   return self.And(ran,total)
  return self.memo('Fun',(F,X,Y),body)
 def Bij(self,F,X,Y):
  for A in (F,X,Y):self.rel(A)
  def body():
   inj=self.AllD(lambda x:self.AllD(lambda y:self.I(self.App(F,x,y),self.AllD(lambda z:self.I(self.App(F,z,y),self.Nb(z,x))))))
   onto=self.AllD(lambda y:self.I(self.App(Y,y,y),self.ExD(lambda x:self.App(F,x,y))))
   return self.And(self.Fun(F,X,Y),self.And(inj,onto))
  return self.memo('Bij',(F,X,Y),body)
 def export(self,roots):
  if self.stack:raise ValueError('open binder scope')
  return {'format':'positive-supported-definition-block-v1','meaning':'Initial supported relations and Fun/Bij over the AS domain only. Not final EqD or delta_Q.','domain_parameter':self.a,'probe':self.probe,'free_labels':sorted(self.free),'binder_floor':self.floor,'binder_policy':'floor + active depth; sibling scopes reuse labels; neighborhood probe separately reserved','terms':self.terms,'roots':roots}

if __name__=='__main__':
 h=Path(__file__).resolve().parent
 e=Expander([1,3,4,6,7,11,12,15,16]);A=(3,4);X=(11,12);Y=(15,16)
 roots={'D_row':e.D(3),'App_row_uv':e.App(A,6,7),'Well_row_support':e.Well(A),'NoApp_row':e.NoApp(A),'EmptyObject_row':e.EmptyObject(3),'Class_X':e.Class(X),'EmptyClass_X':e.EmptyClass(X),'EqRel_AX':e.EqRel(A,X),'Subset_AX':e.Subset(A,X),'RelGuard_A':e.RelGuard(A),'Fun_AXY':e.Fun(A,X,Y),'Bij_AXY':e.Bij(A,X,Y)}
 data=e.export(roots)
 data['sources']={'supported-relations.txt':'cbf348431188c84554d5f0173ca67d45a7a75dc19e11e9bd219273c6609064f6','arithmetic-formulas.txt':'3eb5c54edeb7bbf70601c9749cb4227bdd510388d40481be2f153fd16746f5bd'}
 raw=(json.dumps(data,separators=(',',':'))+'\n').encode();assert len(raw)<1048576
 out=h/'supported-definition-block-v1.json';assert not out.exists();out.write_bytes(raw)
 print(json.dumps({'output':str(out),'sha256':hashlib.sha256(raw).hexdigest(),'nodes':len(e.terms),'bytes':len(raw),'source_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}))
