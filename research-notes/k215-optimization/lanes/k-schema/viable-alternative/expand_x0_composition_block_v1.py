"""First cardinal-X0 definition slice: composition, with full U typing."""
from pathlib import Path
import hashlib,importlib.util,json,time
H=Path(__file__).resolve().parent
p=H/'validated_pu_expander_v1.py';assert hashlib.sha256(p.read_bytes()).hexdigest()=='deb3625cccbf682e29fadac1601ed9be4d0fed5377975e68426a135139f7ae04'
s=importlib.util.spec_from_file_location('validated_pu_for_x0',p);base=importlib.util.module_from_spec(s);s.loader.exec_module(base)

class X0CompositionExpander(base.ValidatedPUExpander):
 def AllURel(self,body):return self.AllPRel(lambda R:self.I(self.U(R),body(R)))
 def ExURel(self,body):return self.ExPRel(lambda R:self.And(self.U(R),body(R)))
 def AllUClass(self,body):return self.AllURel(lambda X:self.I(self.Class(X),body(X)))
 def Compose(self,g,f,h):
  for R in (g,f,h):self.rel(R)
  return self.memo('Compose',(g,f,h),lambda:self.AllD(lambda x:self.AllD(lambda z:self.Iff(self.App(h,x,z),self.ExD(lambda y:self.And(self.App(f,x,y),self.App(g,y,z)))))))
 def X0CompositionClause(self,X):
  self.rel(X)
  return self.memo('X0CompositionClause',(X,),lambda:self.AllUClass(lambda Y:self.AllUClass(lambda Z:self.AllURel(lambda f:self.AllURel(lambda g:self.I(self.And(self.Fun(f,X,Y),self.Fun(g,Y,Z)),self.ExURel(lambda h:self.And(self.Fun(h,X,Z),self.Compose(g,f,h)))))))))

if __name__=='__main__':
 from datetime import datetime,timezone
 start=time.monotonic();e=X0CompositionExpander([1,3,4,11,12,15,16,17,18],node_cap=25000,depth_cap=128,seconds=5)
 try:
  roots={'Compose_g11_f3_h15':e.Compose((11,12),(3,4),(15,16)),'X0Composition_X17':e.X0CompositionClause((17,18))}
  data=e.export(roots);data['format']='positive-x0-composition-definition-block-v1';data['meaning']='Exact first X0 composition clause over U. No X0/cardinal D proof or final J/E0 claim.'
  data['parent_wrapper_sha256']=hashlib.sha256(p.read_bytes()).hexdigest();data['source_arithmetic_sha256']='3eb5c54edeb7bbf70601c9749cb4227bdd510388d40481be2f153fd16746f5bd'
  raw=(json.dumps(data,separators=(',',':'))+'\n').encode();assert len(raw)<1048576
  out=H/'x0-composition-definition-block-v1.json';assert not out.exists();out.write_bytes(raw)
  result={'utc':datetime.now(timezone.utc).isoformat(),'status':'BOUNDED_DEFINITION_CONSTRUCTED_PENDING_REVIEW','nodes':len(e.terms),'bytes':len(raw),'seconds':time.monotonic()-start,'artifact_sha256':hashlib.sha256(raw).hexdigest(),'expander_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
 except base.parent.m.Limit as err:
  result={'utc':datetime.now(timezone.utc).isoformat(),'status':'CAP_REACHED_NO_DEFINITION_ARTIFACT','nodes':len(e.terms),'seconds':time.monotonic()-start,'error':str(err),'expander_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
 out=H/'x0-composition-definition-build.json';assert not out.exists();out.write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result))
