"""Exact three-clause X0 definition with current-U relation quantifiers."""
from pathlib import Path
import hashlib,importlib.util,json,time
H=Path(__file__).resolve().parent
p=H/'expand_x0_composition_block_v1.py';assert hashlib.sha256(p.read_bytes()).hexdigest()=='e1121a17c837d7b4f381409244343be73ac7586b60059f0455ccdc625bf04684'
s=importlib.util.spec_from_file_location('x0_full_composition_parent',p);parent=importlib.util.module_from_spec(s);s.loader.exec_module(parent)
class X0FullExpander(parent.X0CompositionExpander):
 def SingletonClass(self,Y,y):
  self.rel(Y);self.label(y)
  return self.memo('SingletonClass',(Y,y),lambda:self.AllD(lambda z:self.Iff(self.App(Y,z,z),self.Nb(z,y))))
 def ConstantEdges(self,f,X,y):
  self.rel(f);self.rel(X);self.label(y)
  return self.memo('ConstantEdges',(f,X,y),lambda:self.AllD(lambda x:self.I(self.App(X,x,x),self.App(f,x,y))))
 def InverseEdges(self,g,f):
  self.rel(g);self.rel(f)
  return self.memo('InverseEdges',(g,f),lambda:self.AllD(lambda x:self.AllD(lambda y:self.Iff(self.App(g,y,x),self.App(f,x,y)))))
 def X0ConstantClause(self,X):
  self.rel(X)
  return self.memo('X0ConstantClause',(X,),lambda:self.AllD(lambda y:self.AllUClass(lambda Y:self.I(self.SingletonClass(Y,y),self.ExURel(lambda f:self.And(self.Fun(f,X,Y),self.ConstantEdges(f,X,y)))))))
 def X0InverseClause(self,X):
  self.rel(X)
  def with_target(Y):
   return self.AllURel(lambda f:self.I(self.Bij(f,X,Y),self.ExURel(lambda g:self.And(self.Bij(g,Y,X),self.InverseEdges(g,f)))))
  return self.memo('X0InverseClause',(X,),lambda:self.AllUClass(with_target))
 def X0(self,X):
  self.rel(X)
  return self.memo('X0',(X,),lambda:self.And(self.Class(X),self.And(self.X0CompositionClause(X),self.And(self.X0ConstantClause(X),self.X0InverseClause(X)))))
 def EmptyX0Implication(self,X):
  self.rel(X)
  return self.I(self.And(self.Class(X),self.EmptyClass(X)),self.X0(X))
if __name__=='__main__':
 from datetime import datetime,timezone
 start=time.monotonic();e=X0FullExpander([1,3,4,11,12,15,16,17,18],node_cap=25000,depth_cap=128,seconds=25)
 try:
  X=(17,18)
  roots={'Class_X17':e.Class(X),'EmptyClass_X17':e.EmptyClass(X),'UDomain_X17':e.UDomain(X),'X0Composition_X17':e.X0CompositionClause(X),'X0Constant_X17':e.X0ConstantClause(X),'X0Inverse_X17':e.X0InverseClause(X),'X0_X17':e.X0(X),'EmptyClassImpliesX0_X17':e.EmptyX0Implication(X),'AllCurrentRelationsEmptyClassImpliesX0':e.AllURel(e.EmptyX0Implication)}
  data=e.export(roots);data['format']='positive-full-x0-definition-block-v1';data['meaning']='Complete source X0 and its exact proposed empty-class assembly endpoint. Definitions only; no endpoint proof or final cardinal D/J claim.'
  data['sources']={'supported-relations.txt':'cbf348431188c84554d5f0173ca67d45a7a75dc19e11e9bd219273c6609064f6','arithmetic-formulas.txt':'3eb5c54edeb7bbf70601c9749cb4227bdd510388d40481be2f153fd16746f5bd','finite-comprehension-list.txt':'3782eb6fa0d7e0ec0e5dd0228e0bba1a9cb1cc980dd52c7c78ba743f4161f528'}
  data['composition_expander_sha256']=hashlib.sha256(p.read_bytes()).hexdigest()
  raw=(json.dumps(data,separators=(',',':'))+'\n').encode();assert len(raw)<2097152 and time.monotonic()-start<25
  out=H/'x0-full-definition-block-v1.json';assert not out.exists();out.write_bytes(raw)
  report={'utc':datetime.now(timezone.utc).isoformat(),'status':'FULL_X0_DEFINITION_CONSTRUCTED_PENDING_REVIEW','artifact_sha256':hashlib.sha256(raw).hexdigest(),'bytes':len(raw),'nodes':len(e.terms),'seconds':time.monotonic()-start,'expander_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'roots':roots}
 except parent.base.parent.m.Limit as ex:
  report={'utc':datetime.now(timezone.utc).isoformat(),'status':'BOUNDED_FULL_X0_DEFINITION_STOPPED','error':str(ex),'nodes':len(e.terms),'seconds':time.monotonic()-start,'expander_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
 out=H/'x0-full-definition-build.json';assert not out.exists();out.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report,indent=2))
