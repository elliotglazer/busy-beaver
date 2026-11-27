"""Exact cardinal D and Zero definition expansion. No proof generation."""
from pathlib import Path
from datetime import datetime,timezone
import hashlib,importlib.util,json,time
H=Path(__file__).resolve().parent;W=H.parents[2];K=W/'lanes/k-schema/viable-alternative'
FULLPIN='c00611d08bc87656ecd7a79ac6c8d4e04d89267495a768bd02029d94344cd5cb';OLDPIN='07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f'
p=K/'expand_x0_full_block_v1.py';assert hashlib.sha256(p.read_bytes()).hexdigest()==FULLPIN
spec=importlib.util.spec_from_file_location('accepted_full_x0_for_cardinal',p);parent=importlib.util.module_from_spec(spec);spec.loader.exec_module(parent)
oldraw=(K/'x0-full-definition-block-v1.json').read_bytes();assert hashlib.sha256(oldraw).hexdigest()==OLDPIN;old=json.loads(oldraw)
class CardinalExpander(parent.X0FullExpander):
 def CardinalHereditary(self,X):
  self.rel(X)
  return self.memo('CardinalHereditary',(X,),lambda:self.AllUClass(lambda Y:self.I(self.Subset(Y,X),self.X0(Y))))
 def CardinalD(self,X):
  self.rel(X)
  return self.memo('CardinalD',(X,),lambda:self.And(self.Class(X),self.CardinalHereditary(X)))
 def Zero(self,X):
  self.rel(X)
  return self.memo('Zero',(X,),lambda:self.And(self.CardinalD(X),self.EmptyClass(X)))
if __name__=='__main__':
 start=time.monotonic();e=CardinalExpander(old['free_labels'],node_cap=100000,depth_cap=128,seconds=25);X=(17,18)
 try:
  roots={'Class_X17':e.Class(X),'EmptyClass_X17':e.EmptyClass(X),'UDomain_X17':e.UDomain(X),'X0Composition_X17':e.X0CompositionClause(X),'X0Constant_X17':e.X0ConstantClause(X),'X0Inverse_X17':e.X0InverseClause(X),'X0_X17':e.X0(X),'EmptyClassImpliesX0_X17':e.EmptyX0Implication(X),'AllCurrentRelationsEmptyClassImpliesX0':e.AllURel(e.EmptyX0Implication)}
  assert roots==old['roots'] and e.terms==old['terms']
  roots.update({'NoApp_X17':e.NoApp(X),'CardinalHereditary_X17':e.CardinalHereditary(X),'CardinalD_X17':e.CardinalD(X),'Zero_X17':e.Zero(X)})
  roots['CurrentZeroTyped_X17']=e.And(e.UDomain(X),e.Zero(X))
  roots['CurrentZeroWitness']=e.ExURel(e.Zero)
  data=e.export(roots);data.update({'format':'positive-cardinal-d-zero-definition-v1','meaning':'Exact source cardinal D and Zero, with separately exposed current-U typing. Definition expansion only; no X0/D/Zero/J or final interpretation proof.','full_x0_parent_sha256':OLDPIN,'full_x0_expander_sha256':FULLPIN,'sources':old['sources'],'retained_parent_nodes':len(old['terms'])})
  raw=(json.dumps(data,separators=(',',':'))+'\n').encode();assert len(raw)<=3*1024*1024 and time.monotonic()-start<25
  out=H/'cardinal-d-zero-definition-v1.json';assert not out.exists();out.write_bytes(raw)
  report={'utc':datetime.now(timezone.utc).isoformat(),'status':'DEFINITION_CONSTRUCTED_PENDING_INDEPENDENT_REVIEW','sha256':hashlib.sha256(raw).hexdigest(),'nodes':len(e.terms),'bytes':len(raw),'seconds':time.monotonic()-start,'roots':roots,'retained_parent_nodes':len(old['terms']),'expander_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
 except parent.parent.base.parent.m.Limit as exc:
  report={'utc':datetime.now(timezone.utc).isoformat(),'status':'BOUND_EXCEEDED_NO_ARTIFACT','nodes':len(e.terms),'error':str(exc),'seconds':time.monotonic()-start}
 out=H/'cardinal-d-zero-definition-build.json';assert not out.exists();out.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report))
