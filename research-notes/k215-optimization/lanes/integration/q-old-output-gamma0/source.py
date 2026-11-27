"""Exact Gamma0 support-existential source reconstruction, without proof imports."""
from pathlib import Path
from functools import lru_cache
import hashlib,json,time
HERE=Path(__file__).resolve().parent;W=HERE.parents[2]
PINS={'required':('lanes/integration/q-old-output-pt-source-review/required-formulas.json','31f0e9daef2cb95590c6ba9259dd550bb272b8bd023bf28428ee2e7a46145168'),'raw_C1':('lanes/k-schema/viable-alternative/native-c1-whole-witness-coordinate-certificate.json','4ff4d4064fb41f21e6b4ca360881751c964aeec0e96ad37a9a7103c3f57c3c86')}
def read_source():
 start=time.monotonic();docs={};pool={};terms=[]
 def node(*r):
  if r not in pool:pool[r]=len(terms);terms.append(r)
  return pool[r]
 def rd(doc):
  @lru_cache(None)
  def get(j):
   r=doc['terms'][j]
   if r[0]=='NUM':return node(*r)
   assert r[0]in('R','I','Q');return node(r[0],get(r[1]),get(r[2]))
  return get
 for name,(path,pin)in PINS.items():
  raw=(W/path).read_bytes();assert len(raw)<3*1048576 and hashlib.sha256(raw).hexdigest()==pin
  docs[name]=json.loads(raw);assert len(docs[name]['terms'])<50000
 req,raw=docs['required'],docs['raw_C1'];rr,ar=rd(req),rd(raw);F=node('NUM',1);I=lambda a,b:node('I',a,b)
 def im(j):assert terms[j][0]=='I';return terms[j][1:]
 def neg(j):a,b=im(j);assert b==F;return a
 def both(j):a,b=im(neg(j));return a,neg(b)
 def q(j,n):assert terms[j][0]=='Q'and terms[terms[j][1]]==('NUM',n);return terms[j][2]
 def ex(j,n):return neg(q(neg(j),n))
 def allD(j,n):return im(q(j,n))
 root=next(x for x in raw['templates']if x['name']==raw['roots'][0]);_,j=im(ar(root['output']));_,j=both(ex(j,27));j,_=both(ex(j,28))
 for k in range(3):_,j=both(j)
 u,_=both(j);assert u==ar(18676)
 _,j=allD(u,40);_,j=allD(j,41);_,j=im(j);_,j=im(j);_,j=both(ex(j,42));_,j=both(ex(j,43));_,j=both(j);pt,_=both(j);assert pt==ar(7457)
 _,j=allD(pt,17);_,j=allD(j,21);_,j=im(j);_,p0=im(j);assert p0==ar(7385)
 clause,_=both(p0);assert clause==ar(6617)
 _,j=allD(clause,20);_,j=allD(j,12);guard,j=im(j);_,source=both(ex(j,27))
 keys=['Gamma0Stage1Source','Gamma0Stage1Target','Gamma0Stage1RequiredArrow','Gamma0FilterFixed27_20','Gamma0SourceParameterGuard','Gamma0SourceOutputDomain','Gamma0TargetOutputDomain','Gamma0SourceOutputWell','Gamma0TargetOutputWell','Gamma0Source','Gamma0Target']
 roots={k:rr(req['roots'][k])for k in keys};assert roots['Gamma0Source']==clause and roots['Gamma0Stage1Source']==source and roots['Gamma0SourceParameterGuard']==guard
 target=roots['Gamma0Stage1Target'];assert roots['Gamma0Stage1RequiredArrow']==I(source,target)
 da,rest=both(ex(source,28));wa,fa=both(rest);db,rest=both(ex(target,23));wb,fb=both(rest)
 assert da==roots['Gamma0SourceOutputDomain']and db==roots['Gamma0TargetOutputDomain']and wa==roots['Gamma0SourceOutputWell']and wb==roots['Gamma0TargetOutputWell']and fa==fb==roots['Gamma0FilterFixed27_20']
 @lru_cache(None)
 def free(j):
  r=terms[j]
  if r[0]=='NUM':return frozenset()
  if r[0]=='R':return frozenset(terms[x][1]for x in r[1:])
  if r[0]=='I':return free(r[1])|free(r[2])
  return free(r[2])-{terms[r[1]][1]}
 assert free(source)==free(target)=={1,17,20,27}
 report={'source_pins':{k:v[1]for k,v in PINS.items()},'source_positions':{'U':18676,'output_PT':7457,'P0':7385,'Gamma0':6617,'ultimate_specialized_Gamma0':297},'free_labels':[1,17,20,27],'entire_filter_identical':True,'source_terms_visited':len(terms),'seconds':time.monotonic()-start}
 return req,keys,report
if __name__=='__main__':
 req,keys,report=read_source();out=HERE/'source-preflight.json';out.open('x',encoding='utf-8').write(json.dumps(report,indent=2)+'\n');print(json.dumps(report,indent=2))
