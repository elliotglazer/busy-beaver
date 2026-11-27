"""Exact source and native negative checks for a C1 P guard map."""
from pathlib import Path
from functools import lru_cache
from datetime import datetime,timezone
import sys,json,hashlib,copy,time
H=Path(__file__).resolve().parent;START=time.monotonic();kind=sys.argv[1];assert kind in('well','subset')
CP={'well':'7c45244849ea776997d10a04c49466aad8719a2b71cade8153704afc259f368b','subset':'bc5ace2af1e03cb17b4434d61439c1a59c5a657980faede7476e3c927b83dd1c'}[kind];AP='39b2264ae1ec5c42bb94046fc34131b0e13379e047595ed27c57508259271ebd';BP='65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c';SP='07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f'
def load(n,p):
 raw=(H/n).read_bytes();assert len(raw)<3*2**20 and hashlib.sha256(raw).hexdigest()==p;return json.loads(raw)
C=load('native-c1-p-'+kind+'-guard-certificate.json',CP);A=load('native-c1-whole-p-both-outer-certificate.json',AP);B=load('native-neighborhood-probe-change-certificate.json',BP);S=load('x0-full-definition-block-v1.json',SP)
p=H/'review_native_empty_relation_steps.py';assert hashlib.sha256(p.read_bytes()).hexdigest()=='c4058807e8ae9eb19d45662e52bc4e8b84bca72ec5fa000e96040c2893cca9d1';env={'__file__':str(p)};exec(compile(p.read_text().split('SUBPIN=')[0],str(p),'exec'),env);replay=env['ns']['replay']
def fields(c,j):
 ts=c['terms'];ds=[]
 for label in(29,30):
  z=ts[j];assert z[0]=='Q'and ts[z[1]]==['NUM',label];z=ts[z[2]];assert z[0]=='I';ds.append(z[1]);j=z[2]
 z=ts[j];assert z[0]=='I';w,j=z[1:];z=ts[j];assert z[0]=='I';su,p0=z[1:];return ds,w,su,p0
sc=next(s for s in A['templates']if s['name']=='c1WholePBothOuterBinders');assert A['terms'][sc['output']][0]=='I';ar=A['terms'][sc['output']][2];assert ar==A['definitions']['OuterAlignedOldP29_30'];oldf=fields(A,ar);newf=fields(S,7079)
assert oldf==([8128,8341],23215,8733,9149)and newf==([723,728],3209,6112,7073);idx=1 if kind=='well' else 2;oi,ni=oldf[idx],newf[idx];expectedfv={1,29,30}if kind=='well'else{1,27,29};gc=118 if kind=='well' else 130

def check(c):
 assert time.monotonic()-START<25
 ts=c['terms'];pool={tuple(z):i for i,z in enumerate(ts)};I=lambda a,b:pool['I',a,b]
 assert c['parent_certificate_sha256']==BP and c['aligned_whole_p_sha256']==AP and c['full_x0_sha256']==SP
 assert c['templates'][:97]==B['templates']and ts[:len(B['terms'])]==B['terms']and len(c['templates'])==98
 def importer(src):
  @lru_cache(None)
  def go(j):
   z=src['terms'][j];return pool[tuple(z)]if z[0]=='NUM'else pool[z[0],go(z[1]),go(z[2])]
  return go
 old=importer(A)(oi);new=importer(S)(ni);assert c['definitions']=={'CanonicalGuard':new,'AlignedOldGuard':old}
 name='c1CanonicalWell29_30ToAlignedOld'if kind=='well'else'c1CanonicalSubset29_27ToAlignedOld';sc=c['templates'][-1];assert c['roots']==[name]and sc['name']==name and sc['output']==I(new,old)and not(sc['parameters']or sc['guards'])
 @lru_cache(None)
 def fv(j):
  z=ts[j]
  if z[0]=='NUM':assert z[1]==1;return frozenset()
  if z[0]=='R':return frozenset(ts[k][1]for k in z[1:])
  if z[0]=='I':return fv(z[1])|fv(z[2])
  assert z[0]=='Q';return fv(z[2])-{ts[z[1]][1]}
 assert fv(old)==fv(new)==expectedfv
 gs=[]
 for a,b in sc['disequalities']:
  assert ts[a][0]==ts[b][0]=='NUM'and type(ts[a][1])is int and type(ts[b][1])is int and ts[a][1]!=ts[b][1];gs.append(tuple(sorted((ts[a][1],ts[b][1]))))
 assert len(gs)==len(set(gs))==gc
 assert not any(r['rule']in('HYP','GATE','CODE_ALIAS_R00')for r in sc['proof']);done=replay(c)[0]
 return {'templates':len(done),'terms':len(ts),'rows':len(sc['proof']),'guards':gc,'canonical_id':ni,'aligned_old_id':oi,'free_labels':sorted(expectedfv)}
result=check(C);negative=[]
def bad(name,edit,native=False):
 c=copy.deepcopy(C);edit(c)
 try:(replay if native else check)(c)
 except(AssertionError,KeyError,IndexError,ValueError,TypeError):negative.append(name)
 else:raise AssertionError(name)
bad('wrong aligned source',lambda c:c.__setitem__('aligned_whole_p_sha256','0'*64))
bad('replace canonical by old',lambda c:c['definitions'].__setitem__('CanonicalGuard',c['definitions']['AlignedOldGuard']))
bad('bare guard',lambda c:c['templates'][-1].__setitem__('output',c['definitions']['AlignedOldGuard']))
bad('open HYP',lambda c:c['templates'][-1]['proof'][0].__setitem__('rule','HYP'),True)
def selfmp(c):
 j,r=next((j,r)for j,r in enumerate(c['templates'][-1]['proof'])if r['rule']=='MP');r['args'][0]=j
bad('self MP',selfmp,True)
def gen(c):
 pool={tuple(z):i for i,z in enumerate(c['terms'])};r=next(r for r in c['templates'][-1]['proof']if r['rule']=='GEN');r['args'][0]=pool['NUM',29]
bad('wrong GEN to free row29',gen,True)
def probe(c):
 r=next(r for r in c['templates'][-1]['proof']if r['rule']=='CALL'and r['args'][0]=='neighborhoodProbe4096To100');r['args'][0]='neighborhoodProbe100To4096'
bad('reverse paid probe',probe,True)
for k in(0,1,10,20,40,60,80,100,gc-1):bad('missing guard '+str(k),lambda c,k=k:c['templates'][-1]['disequalities'].pop(k),True)
assert time.monotonic()-START<25
r={'utc':datetime.now(timezone.utc).isoformat(),'status':'C1_P_GUARD_SOURCE_NATIVE_CHECKS_PASS','kind':kind,'certificate_sha256':CP,'checker_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'result':result,'negative_controls':negative,'seconds':time.monotonic()-START,'scope':'Exact contravariant guard only; no P0 or whole P7079 proof.'}
o=H/('native-c1-p-'+kind+'-guard-check.json');assert not o.exists();o.write_text(json.dumps(r,indent=2)+'\n');print(json.dumps(r,indent=2))
