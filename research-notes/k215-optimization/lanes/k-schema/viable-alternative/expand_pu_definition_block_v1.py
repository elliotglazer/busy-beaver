"""Exact Gamma11/P0/P/U definition expansion over initial supported relations."""
from pathlib import Path
import importlib.util,hashlib,json
H=Path(__file__).resolve().parent
base=H/'expand_supported_definition_block_v1.py'
assert hashlib.sha256(base.read_bytes()).hexdigest()=='f89cc489e62d94443b1608da5dcb26dc5917a6b9ac008a9cfa018da2434ed51b'
s=importlib.util.spec_from_file_location('supported_definition_base_v1',base);m=importlib.util.module_from_spec(s);s.loader.exec_module(m)

class PUExpander(m.Expander):
 def Gamma(self,i,x,y,params):
  self.label(x);self.label(y)
  arity=0 if i==4 else 2 if i in (2,3,5,8,9,10) else 1
  if type(i)is not int or not 0<=i<=10 or len(params)!=arity:raise ValueError('Gamma signature')
  if i==5:
   for a in params:self.label(a)
  else:
   for A in params:self.rel(A)
  def body():
   if i==0:return self.App(params[0],x,y)
   if i==1:return self.N(self.App(params[0],x,y))
   if i==2:return self.Or(self.App(params[0],x,y),self.App(params[1],x,y))
   if i==3:return self.And(self.App(params[0],x,y),self.App(params[1],x,y))
   if i==4:return self.Nb(x,y)
   if i==5:return self.N(self.And(self.Nb(x,params[0]),self.Nb(y,params[1])))
   if i==6:return self.App(params[0],x,x)
   if i==7:return self.App(params[0],y,y)
   if i==8:return self.And(self.Nb(x,y),self.ExD(lambda z:self.And(self.App(params[0],z,z),self.App(params[1],z,y))))
   if i==9:return self.And(self.Nb(x,y),self.ExD(lambda z:self.And(self.App(params[0],z,z),self.App(params[1],x,z))))
   return self.And(self.Nb(x,y),self.ExD(lambda z:self.And(self.App(params[0],x,z),self.App(params[1],x,z))))
  return self.memo('Gamma',(i,x,y,params),body)
 def Filter(self,R,T,i,params):
  self.rel(R);self.rel(T)
  return self.AllD(lambda x:self.AllD(lambda y:self.Iff(self.App(T,x,y),self.And(self.App(R,x,y),self.Gamma(i,x,y,params)))))
 def P0Clause(self,R,i):
  self.rel(R)
  if type(i)is not int or not 0<=i<=10:raise ValueError('Gamma index')
  def core(params):return self.ExRel(lambda T:self.Filter(R,T,i,params))
  def body():
   if i==4:return core(())
   if i==5:return self.AllD(lambda u:self.AllD(lambda v:core((u,v))))
   if i in (0,1,6,7):return self.AllRel(lambda A:core((A,)))
   return self.AllRel(lambda A:self.AllRel(lambda B:core((A,B))))
  return self.memo('P0Clause',(R,i),body)
 def P0(self,R):
  self.rel(R)
  def body():
   clauses=[self.P0Clause(R,i) for i in range(11)];out=clauses[-1]
   for c in reversed(clauses[:-1]):out=self.And(c,out)
   return out
  return self.memo('P0',(R,),body)
 def P(self,R):
  self.rel(R)
  return self.memo('P',(R,),lambda:self.AllRel(lambda S:self.I(self.Subset(S,R),self.P0(S))))
 def PDomain(self,R):
  self.rel(R)
  return self.And(self.RelGuard(R),self.P(R))
 def AllPRel(self,body):return self.AllRel(lambda S:self.I(self.P(S),body(S)))
 def ExPRel(self,body):return self.ExRel(lambda S:self.And(self.P(S),body(S)))
 def UnionGraph(self,T,R,S):
  for A in (T,R,S):self.rel(A)
  return self.AllD(lambda x:self.AllD(lambda y:self.Iff(self.App(T,x,y),self.Or(self.App(R,x,y),self.App(S,x,y)))))
 def U(self,R):
  self.rel(R)
  return self.memo('U',(R,),lambda:self.AllPRel(lambda S:self.ExPRel(lambda T:self.UnionGraph(T,R,S))))
 def UDomain(self,R):
  self.rel(R)
  return self.And(self.RelGuard(R),self.And(self.P(R),self.U(R)))

if __name__=='__main__':
 e=PUExpander([1,3,4,11,12],probe=4096,node_cap=25000,seconds=5)
 R=(3,4);B=(11,12)
 roots={'P0_bound11':e.P0(B),'P_row3':e.P(R),'PDomain_row3support4':e.PDomain(R),'U_row3':e.U(R),'UDomain_row3support4':e.UDomain(R)}
 data=e.export(roots);data['format']='positive-pu-definition-block-v1';data['meaning']='Initial P0/P and P-restricted U body. Not cardinal D/J/delta_Q or final EqD.'
 data['gamma_clauses_bound11']=[e.P0Clause(B,i) for i in range(11)]
 data['sources']={'supported-relations.txt':'cbf348431188c84554d5f0173ca67d45a7a75dc19e11e9bd219273c6609064f6','arithmetic-formulas.txt':'3eb5c54edeb7bbf70601c9749cb4227bdd510388d40481be2f153fd16746f5bd','finite-comprehension-list.txt':'3782eb6fa0d7e0ec0e5dd0228e0bba1a9cb1cc980dd52c7c78ba743f4161f528'}
 data['base_expander_sha256']=hashlib.sha256(base.read_bytes()).hexdigest()
 raw=(json.dumps(data,separators=(',',':'))+'\n').encode();assert len(raw)<1048576
 out=H/'pu-definition-block-v1.json';assert not out.exists();out.write_bytes(raw)
 print(json.dumps({'output':str(out),'sha256':hashlib.sha256(raw).hexdigest(),'nodes':len(e.terms),'bytes':len(raw),'source_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}))
