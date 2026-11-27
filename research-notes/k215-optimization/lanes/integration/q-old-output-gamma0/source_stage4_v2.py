"""Stage4 source: exact final Gamma0 parameter-row20->12, full raw target ancestry."""
from pathlib import Path
from functools import lru_cache
import hashlib,json,time
HERE=Path(__file__).resolve().parent;W=HERE.parents[2]
assert hashlib.sha256((HERE/'source_stage3_v2.py').read_bytes()).hexdigest()=='a25735ee5e4fee98f3607eca0b38891f727aafc31dedf00df18879395e886f07'
from source_stage3_v2 import read_source as previous_source

def read_source():
 start=time.monotonic();data,keys,prior=previous_source();roots=data['roots']
 def parser(doc):
  tt=doc['terms']
  @lru_cache(None)
  def parse(j):
   r=tt[j]
   if r[0]=='NUM':assert r[1]==1;return ('F',)
   if r[0]=='R':return ('R',tt[r[1]][1],tt[r[2]][1])
   if r[0]=='I':return ('I',parse(r[1]),parse(r[2]))
   assert r[0]=='Q';return ('Q',tt[r[1]][1],parse(r[2]))
  return parse
 @lru_cache(None)
 def free(x):
  if x[0]=='F':return frozenset()
  if x[0]=='R':return frozenset(x[1:])
  if x[0]=='I':return free(x[1])|free(x[2])
  return free(x[2])-{x[1]}
 @lru_cache(None)
 def labels(x):
  if x[0]=='F':return frozenset()
  if x[0]=='R':return frozenset(x[1:])
  if x[0]=='I':return labels(x[1])|labels(x[2])
  return labels(x[2])|{x[1]}
 @lru_cache(None)
 def sub(x,v,w):
  if v not in free(x):return x
  if x[0]=='R':return ('R',*(w if z==v else z for z in x[1:]))
  if x[0]=='I':return ('I',sub(x[1],v,w),sub(x[2],v,w))
  assert x[0]=='Q';n,body=x[1:]
  if n==v:return x
  if n==w:
   fresh=max(labels(body)|{v,w})+1;body=sub(body,n,fresh);n=fresh
  return ('Q',n,sub(body,v,w))
 def im(t):assert t[0]=='I';return t[1:]
 def neg(t):a,f=im(t);assert f==('F',);return a
 def both(t):a,b=im(neg(t));return a,neg(b)
 def q(t,n):assert t[:2]==('Q',n);return t[2]
 def ex(t,n):return neg(q(neg(t),n))
 def alld(t,n):return im(q(t,n))
 parse=parser(data);a=parse(roots['Gamma0Stage4Source']);b=parse(roots['Gamma0Stage4Target'])
 assert a[:2]==('Q',20)and b[:2]==('Q',12)and 12 not in labels(a[2])
 assert b[2]==sub(a[2],20,12)and free(a)==free(b)=={1,17}
 d20,s3=alld(a,20);assert s3==parse(roots['Gamma0Stage3Target'])
 original=parse(roots['Gamma0Source']);od20,_=alld(original,20);assert d20==od20
 assert b==parse(roots['Gamma0Target'])
 pins={'raw_C2':('lanes/k-schema/viable-alternative/native-c2-whole-witness-coordinate-certificate.json','ca1fa0f1cd297eeab4814eeeb9a2a0543fc9a48359e423737a4147c50411cbad'),'specialization':('lanes/equality-seed/full-q-n-calculus/native-whole-c2-u-specialization22-to27-linked-certificate.json','aad3dff012c6e2880ed106a918fa395ba8803a1b587e8118b1d8851fae1213e6')}
 docs={}
 for key,(rel,pin)in pins.items():
  raw=(W/rel).read_bytes();assert len(raw)<3*1048576 and hashlib.sha256(raw).hexdigest()==pin;docs[key]=json.loads(raw);assert len(docs[key]['terms'])<50000
 c2,sp=docs['raw_C2'],docs['specialization'];cr,sr=parser(c2),parser(sp)
 assert len(c2['roots'])==1;root=next(t for t in c2['templates']if t['name']==c2['roots'][0])
 _,j=im(cr(root['output']));_,j=both(ex(j,22));j,_=both(ex(j,23))
 for _ in range(3):_,j=both(j)
 u,_=both(j);assert u==cr(18676)
 general,special=im(sr(sp['output']));assert special==sub(q(general,22),22,27)
 su,_=im(special);assert su==sr(4047)==sub(u,22,27)
 _,j=alld(su,40);_,j=alld(j,41);_,j=im(j);_,j=im(j);_,j=both(ex(j,42));_,j=both(ex(j,43));_,j=both(j);pt,_=both(j);assert pt==sr(1111)
 _,j=alld(pt,17);_,j=alld(j,20);_,j=im(j);_,p0=im(j);assert p0==sr(1065)
 target,_=both(p0);assert target==sr(297)==b
 keys=keys+['Gamma0Stage4Source','Gamma0Stage4Target','Gamma0Stage4RequiredArrow'];assert parse(roots['Gamma0Stage4RequiredArrow'])==('I',a,b)
 report={'stage':4,'source_pins':{**prior['source_pins'],**{k:v[1]for k,v in pins.items()}},'source_positions':{**prior['source_positions'],'specialized_U':4047,'specialized_PT':1111,'specialized_P0':1065,'specialized_Gamma0':297},'earlier_stage_source_checks':prior,'free_labels':[1,17],'fresh12_absent_from_A4':True,'parameter_row_changed':[20,12],'actual_specialized_target_reconstructed':True,'previous_source_reader_sha256':hashlib.sha256((HERE/'source_stage3_v2.py').read_bytes()).hexdigest(),'seconds':time.monotonic()-start}
 return data,keys,report
if __name__=='__main__':
 data,keys,r=read_source();(HERE/'stage4-source-preflight-v2.json').open('x',encoding='utf-8').write(json.dumps(r,indent=2)+'\n');print(json.dumps({k:v for k,v in r.items()if k!='earlier_stage_source_checks'},indent=2))
