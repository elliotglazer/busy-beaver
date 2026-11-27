"""Independent exact Gamma3 source and six-binder plan; no proof imports/replay."""
from pathlib import Path
from functools import lru_cache
import hashlib,json,time
HERE=Path(__file__).resolve().parent;W=HERE.parents[2]
PINS={
 'raw_C1':('lanes/k-schema/viable-alternative/native-c1-whole-witness-coordinate-certificate.json','4ff4d4064fb41f21e6b4ca360881751c964aeec0e96ad37a9a7103c3f57c3c86'),
 'raw_C2':('lanes/k-schema/viable-alternative/native-c2-whole-witness-coordinate-certificate.json','ca1fa0f1cd297eeab4814eeeb9a2a0543fc9a48359e423737a4147c50411cbad'),
 'specialization':('lanes/equality-seed/full-q-n-calculus/native-whole-c2-u-specialization22-to27-linked-certificate.json','aad3dff012c6e2880ed106a918fa395ba8803a1b587e8118b1d8851fae1213e6'),
 'required':('lanes/integration/q-old-output-pt-source-review/required-formulas.json','31f0e9daef2cb95590c6ba9259dd550bb272b8bd023bf28428ee2e7a46145168')}
def read_source():
 start=time.perf_counter();ts=[];pool={};docs={}
 def mk(*r):
  assert time.perf_counter()-start<20 and len(ts)<50000
  if r not in pool:pool[r]=len(ts);ts.append(r)
  return pool[r]
 def Nn(n):return mk('NUM',n)
 F=Nn(1);I=lambda a,b:mk('I',a,b);Q=lambda v,b:mk('Q',Nn(v),b);R=lambda a,b:mk('R',Nn(a),Nn(b))
 N=lambda a:I(a,F);AND=lambda a,b:N(I(a,N(b)));IFF=lambda a,b:AND(I(a,b),I(b,a));EX=lambda n,b:N(Q(n,N(b)))
 D=lambda n:Q(2,I(R(1,2),R(n,2)));AD=lambda n,b:Q(n,I(D(n),b));ED=lambda n,b:EX(n,AND(D(n),b))
 NB=lambda x,y:AND(Q(100,IFF(R(x,100),R(y,100))),Q(100,IFF(R(100,x),R(100,y))))
 SING=lambda x,s:AD(10,IFF(R(s,10),NB(10,x)))
 DOUBLE=lambda x,y,s:AD(10,IFF(R(s,10),I(N(NB(10,x)),NB(10,y))))
 PAIR=lambda x,y,p:ED(8,ED(9,AND(SING(x,8),AND(DOUBLE(x,y,9),DOUBLE(8,9,p)))))
 APP=lambda r,x,y:ED(5,AND(R(r,5),PAIR(x,y,5)))
 WELL=lambda r,s:AD(5,AD(6,AD(7,I(AND(R(r,5),PAIR(6,7,5)),AND(R(s,6),R(s,7))))))
 RP=lambda r,s,b:AD(r,AD(s,I(WELL(r,s),b)))
 FILTER=lambda o,a,b:AD(6,AD(7,IFF(APP(o,6,7),AND(APP(17,6,7),AND(APP(a,6,7),APP(b,6,7))))))
 INNER=lambda o,s,a,b:ED(s,AND(WELL(o,s),FILTER(o,a,b)))
 PACK=lambda o,s,a,b:ED(o,INNER(o,s,a,b))
 def reader(doc):
  @lru_cache(None)
  def at(j):
   assert type(j)is int and 0<=j<len(doc['terms']);r=doc['terms'][j]
   if r[0]=='NUM':assert len(r)==2 and type(r[1])is int and r[1]>=0;return Nn(r[1])
   assert r[0]in('R','I','Q')and len(r)==3 and all(type(k)is int and 0<=k<j for k in r[1:]);return mk(r[0],at(r[1]),at(r[2]))
  return at
 for k,(rel,pin)in PINS.items():
  raw=(W/rel).read_bytes();assert len(raw)<3*1048576 and hashlib.sha256(raw).hexdigest()==pin;docs[k]=json.loads(raw);assert len(docs[k]['terms'])<50000
 rd={k:reader(d)for k,d in docs.items()}
 def im(j):assert ts[j][0]=='I';return ts[j][1:]
 def neg(j):a,b=im(j);assert b==F;return a
 def both(j):a,b=im(neg(j));return a,neg(b)
 def q(j,n):assert ts[j][:2]==('Q',Nn(n));return ts[j][2]
 def ex(j,n):return neg(q(neg(j),n))
 def ad(j,n):d,b=im(q(j,n));assert d==D(n);return b
 def ed(j,n):d,b=both(ex(j,n));assert d==D(n);return b
 @lru_cache(None)
 def fv(j):
  r=ts[j]
  if r[0]=='NUM':return frozenset()
  if r[0]=='R':return frozenset(ts[k][1]for k in r[1:])
  if r[0]=='I':return fv(r[1])|fv(r[2])
  return fv(r[2])-{ts[r[1]][1]}
 @lru_cache(None)
 def labels(j):
  r=ts[j]
  if r[0]=='NUM':return frozenset()
  if r[0]=='R':return frozenset(ts[k][1]for k in r[1:])
  if r[0]=='I':return labels(r[1])|labels(r[2])
  return labels(r[2])|{ts[r[1]][1]}
 @lru_cache(None)
 def sub(j,v,w):
  if v==w or v not in fv(j):return j
  r=ts[j]
  if r[0]=='R':return R(*(w if ts[k][1]==v else ts[k][1]for k in r[1:]))
  if r[0]=='I':return I(sub(r[1],v,w),sub(r[2],v,w))
  n=ts[r[1]][1];b=r[2]
  if n==v:return j
  if n==w:
   fresh=max(labels(b)|{v,w})+1;b=sub(b,n,fresh);n=fresh
  return Q(n,sub(b,v,w))
 def recover_u(k,n,m):
  c=docs[k];assert len(c['roots'])==1;s=next(s for s in c['templates']if s['name']==c['roots'][0]);_,j=im(rd[k](s['output']));j=ed(j,n);j,_=both(ex(j,m))
  for _ in range(3):_,j=both(j)
  u,_=both(j);assert u==rd[k](18676);return u
 u1=recover_u('raw_C1',27,28);u2=recover_u('raw_C2',22,23)
 general,special=im(rd['specialization'](docs['specialization']['output']));assert special==sub(q(general,22),22,27)
 us,_=im(special);assert us==sub(u2,22,27)==rd['specialization'](4047)
 def get_p0(u,k,ptid,p0id,support):
  j=ad(ad(u,40),41);_,j=im(j);_,j=im(j);j=ed(ed(j,42),43);_,j=both(j);pt,_=both(j);assert pt==rd[k](ptid)
  j=ad(ad(pt,17),support);_,j=im(j);_,p0=im(j);assert p0==rd[k](p0id);return p0
 p1=get_p0(u1,'raw_C1',7457,7385,21);p2=get_p0(us,'specialization',1111,1065,20)
 def clause(p,i):
  for _ in range(i):_,p=both(p)
  return both(p)[0]
 SOURCE=clause(p1,3);TARGET=clause(p2,3);assert SOURCE==rd['raw_C1'](6756)and TARGET==rd['specialization'](436)
 assert SOURCE==RP(20,12,RP(22,31,PACK(27,28,20,22)))
 assert TARGET==RP(12,21,RP(3,14,PACK(22,23,12,3)))
 rq=docs['required']['roots'];assert SOURCE==rd['required'](rq['Gamma3Source'])and TARGET==rd['required'](rq['Gamma3Target'])
 assert fv(SOURCE)==fv(TARGET)=={1,17}
 # Six local alpha obligations, with contextual boundaries specified explicitly.
 g=[SOURCE]
 s1,t1=INNER(27,28,20,22),INNER(27,23,20,22)
 g.append(RP(20,12,RP(22,31,ED(27,t1))))
 s2=RP(22,31,PACK(27,23,20,22));t2=RP(3,31,PACK(27,23,20,3));g.append(RP(20,12,t2))
 s3,t3=PACK(27,23,20,3),PACK(22,23,20,3);g.append(RP(20,12,RP(3,31,t3)))
 s4,t4=AD(31,I(WELL(3,31),t3)),AD(14,I(WELL(3,14),t3));g.append(RP(20,12,AD(3,t4)))
 s5=AD(12,I(WELL(20,12),RP(3,14,t3)));t5=AD(21,I(WELL(20,21),RP(3,14,t3)));g.append(AD(20,t5))
 s6,t6=g[5],TARGET;g.append(TARGET)
 local=[(s1,t1,28,23,'EX'),(s2,t2,22,3,'ALL'),(s3,t3,27,22,'EX'),(s4,t4,31,14,'ALL'),(s5,t5,12,21,'ALL'),(s6,t6,20,12,'ALL')]
 plan=[]
 for i,(a,b,v,w,kind)in enumerate(local,1):
  body=ex(a,v)if kind=='EX'else q(a,v)
  assert w not in labels(body)
  rebuilt=EX(w,sub(body,v,w))if kind=='EX'else Q(w,sub(body,v,w))
  assert rebuilt==b and fv(a)==fv(b)and fv(g[i-1])==fv(g[i])=={1,17}
  plan.append({'stage':i,'binder':[v,w],'kind':kind,'free_labels':sorted(fv(a)),'fresh_target_absent_from_body':True,'source_body_labels':sorted(labels(body)),'proof_supplied':False})
 assert q(s2,22)==I(D(22),AD(31,I(WELL(22,31),PACK(27,23,20,22))))
 assert 22 in fv(ex(PACK(27,23,20,22),27))and 22 not in labels(ex(s3,27))
 # Complete lexical/context relationships, not just a list of isolated arrows.
 assert g[1]==RP(20,12,s2)and g[2]==RP(20,12,RP(3,31,s3))
 assert g[3]==RP(20,12,AD(3,s4))and g[4]==AD(20,s5)and g[5]==s6
 negatives=[]
 def equal(a,b):assert a==b
 def reject(name,fn):
  try:fn()
  except(AssertionError,ValueError,KeyError,IndexError):negatives.append(name)
  else:raise AssertionError('source corruption accepted '+name)
 reject('Gamma2 implication filter substituted',lambda:equal(SOURCE,clause(p1,2)))
 reject('outside App17 omitted',lambda:equal(FILTER(27,20,22),AD(6,AD(7,IFF(APP(27,6,7),AND(APP(20,6,7),APP(22,6,7)))))))
 bad_tail=AND(APP(17,6,7),AND(APP(20,6,7),N(APP(22,6,7))))
 reject('parameter B negated',lambda:equal(FILTER(27,20,22),AD(6,AD(7,IFF(APP(27,6,7),bad_tail)))))
 reject('shared output witness replaced by parameter A',lambda:equal(INNER(27,28,20,22),INNER(20,28,20,22)))
 reject('first parameter Well omitted',lambda:equal(SOURCE,AD(20,AD(12,RP(22,31,PACK(27,28,20,22))))))
 reject('second parameter Well omitted',lambda:equal(SOURCE,RP(20,12,AD(22,AD(31,PACK(27,28,20,22))))))
 reject('first parameter domain omitted',lambda:equal(SOURCE,Q(20,AD(12,I(WELL(20,12),RP(22,31,PACK(27,28,20,22)))))))
 reject('second parameter domain omitted',lambda:equal(s2,Q(22,AD(31,I(WELL(22,31),PACK(27,23,20,22))))))
 reject('output support domain omitted',lambda:equal(s1,EX(28,AND(WELL(27,28),FILTER(27,20,22)))))
 reject('output Well omitted',lambda:equal(s1,ED(28,FILTER(27,20,22))))
 def wrong_order():assert 22 not in labels(ex(PACK(27,23,20,22),27))
 reject('output27->22 before parameter22->3 captures parameter B',wrong_order)
 reject('wrong specialized target',lambda:equal(TARGET,clause(p2,2)))
 roots={'Gamma3Source':SOURCE,'Gamma3Target':TARGET,'Gamma3RequiredArrow':I(SOURCE,TARGET),'Gamma3FullFilter27_20_22':FILTER(27,20,22),'Gamma3SourceOutputWell':WELL(27,28),'Gamma3TargetOutputWell':WELL(27,23),'Gamma3ParameterAWell':WELL(20,12),'Gamma3ParameterBWell':WELL(22,31),'RawC1P0_7385':p1,'SpecializedP0_1065':p2}
 for i,(a,b,*_)in enumerate(local,1):roots.update({f'Gamma3Stage{i}Source':a,f'Gamma3Stage{i}Target':b,f'Gamma3Stage{i}RequiredArrow':I(a,b),f'Gamma3AfterStage{i}':g[i]})
 serial=[];memo={}
 def put(j):
  if j in memo:return memo[j]
  r=ts[j];row=list(r)if r[0]=='NUM'else[r[0],put(r[1]),put(r[2])];memo[j]=len(serial);serial.append(row);return memo[j]
 doc={'format':'exact-old-output-gamma3-source-plan-v1','terms':serial,'roots':{k:put(v)for k,v in roots.items()},'scope':'Source obligations only. No native proof or implicit alpha inference.'}
 keys=list(doc['roots']);report={'status':'EXACT_GAMMA3_SOURCE_AND_CAPTURE_SAFE_PLAN_PASS','source_reader_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'source_pins':{k:v[1]for k,v in PINS.items()},'source_positions':{'raw_C1_U':18676,'output_PT':7457,'P0':7385,'Gamma3':6756,'specialized_U':4047,'specialized_PT':1111,'specialized_P0':1065,'specialized_Gamma3':436},'source_grammar':'RP20,12 RP22,31 ExD27 ExD28(Well27,28 AND AllD6 AllD7(App27 iff (App17 AND (App20 AND App22))))','target_grammar':'RP12,21 RP3,14 ExD22 ExD23(Well22,23 AND AllD6 AllD7(App22 iff (App17 AND (App12 AND App3))))','free_labels':[1,17],'stage1_free_labels':[1,17,20,22,27],'capture_collision':'Output27->22 is forbidden while parameter B22 remains free in that output body. Move the actual bound parameter22->3 first.','plan':plan,'native_replays':0,'proof_generation':False,'negative_controls':negatives,'working_terms':len(ts),'serialized_terms':len(serial),'seconds':time.perf_counter()-start}
 assert report['seconds']<20 and len(serial)<50000
 return doc,keys,report
if __name__=='__main__':
 doc,keys,r=read_source();raw=(json.dumps(doc,separators=(',',':'))+'\n').encode();assert len(raw)<3*1048576;(HERE/'source-formulas.json').open('xb').write(raw);r['formulas_sha256']=hashlib.sha256(raw).hexdigest();r['formulas_bytes']=len(raw);r['aggregate_bounded_seconds']=r['seconds']+4
 (HERE/'source-plan.json').open('x',encoding='utf-8').write(json.dumps(r,indent=2)+'\n');print(json.dumps(r,indent=2))
