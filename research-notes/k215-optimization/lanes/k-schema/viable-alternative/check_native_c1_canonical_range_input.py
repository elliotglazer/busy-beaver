"""Exact-source and native failure checks for the C1 canonical Range input."""
from pathlib import Path
from functools import lru_cache
from datetime import datetime,timezone
import json,hashlib,copy,time
H=Path(__file__).resolve().parent;START=time.monotonic()
CP='81e30fb2892303a5947e6ac4ea74237f1150fb661434da1da2df6c6265f4b1c6';PP='65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c';WP='4ff4d4064fb41f21e6b4ca360881751c964aeec0e96ad37a9a7103c3f57c3c86';XP='07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f'
def load(n,p):
 raw=(H/n).read_bytes();assert hashlib.sha256(raw).hexdigest()==p;return json.loads(raw)
C=load('native-c1-canonical-range-input-certificate.json',CP);P=load('native-neighborhood-probe-change-certificate.json',PP);W=load('native-c1-whole-witness-coordinate-certificate.json',WP);X=load('x0-full-definition-block-v1.json',XP)
reader=H/'review_native_empty_relation_steps.py';assert hashlib.sha256(reader.read_bytes()).hexdigest()=='c4058807e8ae9eb19d45662e52bc4e8b84bca72ec5fa000e96040c2893cca9d1';env={'__file__':str(reader)};exec(compile(reader.read_text().split('SUBPIN=')[0],str(reader),'exec'),env);replay=env['ns']['replay']
def andparts(c,i):
 t=c['terms'];f=next(j for j,z in enumerate(t)if z==['NUM',1]);q=t[i];assert q[0]=='I'and q[2]==f;a,nb=t[q[1]][1:];b,ff=t[nb][1:];assert ff==f;return a,b
oldr,oldt=andparts(W,W['definitions']['Fun_f31_X11_Y34']);newr,newt=andparts(X,8258);assert (oldr,oldt,newr,newt)==(33260,34016,8142,8255)
def check(c):
 assert time.monotonic()-START<25
 assert c['parent_certificate_sha256']==PP and c['source_witness_sha256']==WP and c['full_x0_sha256']==XP
 assert c['templates'][:97]==P['templates']and c['terms'][:len(P['terms'])]==P['terms']and len(c['templates'])==98
 ts=c['terms'];pool={tuple(z):i for i,z in enumerate(ts)};assert len(pool)==len(ts)
 def im(other,j):
  @lru_cache(None)
  def go(i):
   z=other['terms'][i];return pool[tuple(z)]if z[0]=='NUM'else pool[z[0],go(z[1]),go(z[2])]
  return go(j)
 old=im(W,oldr);new=im(X,newr);s=c['templates'][-1]
 assert c['definitions']=={'CanonicalC1Range23X17Y19':new,'OldCompositionRange23X17Y19':old}
 assert c['roots']==[s['name']]and s['name']=='canonicalC1Range23X17Y19ToOldCompositionRange'and s['output']==pool['I',new,old]and not(s['parameters']or s['guards'])
 @lru_cache(None)
 def fv(i):
  z=ts[i]
  if z[0]=='NUM':assert z[1]==1;return frozenset()
  if z[0]=='R':return frozenset(ts[j][1]for j in z[1:])
  if z[0]=='I':return fv(z[1])|fv(z[2])
  assert z[0]=='Q';return fv(z[2])-{ts[z[1]][1]}
 assert fv(old)==fv(new)=={1,17,19,23}
 # Binding profile is a separate diagnostic, never an inference rule.
 dbpool={}
 def intern(k):
  if k not in dbpool:dbpool[k]=len(dbpool)
  return dbpool[k]
 @lru_cache(None)
 def db(i,scope):
  z=ts[i]
  if z[0]=='NUM':assert z[1]==1;return intern(('false',))
  if z[0]=='I':return intern(('imp',db(z[1],scope),db(z[2],scope)))
  if z[0]=='Q':return intern(('all',db(z[2],(ts[z[1]][1],)+scope)))
  assert z[0]=='R'
  def v(j):
   n=ts[j][1];return ('bound',scope.index(n))if n in scope else('free',n)
  return intern(('mem',v(z[1]),v(z[2])))
 assert db(old,())==db(new,())
 assert len(s['disequalities'])==115
 for a,b in s['disequalities']:assert ts[a][0]==ts[b][0]=='NUM'and ts[a][1]!=ts[b][1]
 assert not any(r['rule']in('HYP','SUBST','ALPHA','CODE_ALIAS_R00','GATE')for r in s['proof'])
 done,sz,dp,ct=replay(c)
 return {'templates':len(done),'rows':len(s['proof']),'guards':115,'free_labels':[1,17,19,23],'binding_profile_nodes':len(dbpool),'tree_nodes':sz[s['name']],'tree_depth':dp[s['name']]}
result=check(C);neg=[]
for mode in ['wrong_direction','bare_range','wrong_source_field','wrong_target_field','wrong_role23','wrong_point19','HYP','bad_Alpha','GEN_capture','self_MP']:
 c=copy.deepcopy(C);t=c['terms'];pool={tuple(z):i for i,z in enumerate(t)};sc=c['templates'][-1];d=c['definitions']
 if mode=='wrong_direction':sc['output']=d['CanonicalC1Range23X17Y19']
 elif mode=='bare_range':sc['output']=d['OldCompositionRange23X17Y19']
 elif mode=='wrong_source_field':d['CanonicalC1Range23X17Y19']=d['OldCompositionRange23X17Y19']
 elif mode=='wrong_target_field':d['OldCompositionRange23X17Y19']=d['CanonicalC1Range23X17Y19']
 elif mode=='wrong_role23':t[pool['NUM',23]]=['NUM',22]
 elif mode=='wrong_point19':t[pool['NUM',19]]=['NUM',20]
 elif mode=='HYP':sc['proof'][0]['rule']='HYP'
 elif mode=='bad_Alpha':next(r for r in sc['proof']if r['rule']=='CALL'and'Alpha'in r['args'][0])['args'][1][0]=pool['NUM',23]
 elif mode=='GEN_capture':next(r for r in sc['proof']if r['rule']=='GEN')['args'][0]=pool['NUM',17]
 else:
  j,r=next((j,r)for j,r in enumerate(sc['proof'])if r['rule']=='MP');r['args'][0]=j
 try:check(c)
 except (AssertionError,KeyError,IndexError,ValueError,TypeError,StopIteration):neg.append(mode)
 else:raise AssertionError(mode)
for i in (0,1,12,24,36,48,60,72,84,96,108,114):
 c=copy.deepcopy(C);del c['templates'][-1]['disequalities'][i]
 try:replay(c)
 except (AssertionError,KeyError,IndexError,ValueError,TypeError):neg.append('missing_guard_'+str(i))
 else:raise AssertionError(i)
assert time.monotonic()-START<25
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'C1_CANONICAL_RANGE_SOURCE_AND_NATIVE_PASS_PENDING_REVIEW','certificate_sha256':CP,'checker_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'result':result,'negative_controls':neg,'seconds':time.monotonic()-START,'scope':'Only exact canonical Range8142 to old33260 at roles23/17/19. Full Fun/C1 remain open.'}
out=H/'native-c1-canonical-range-input-check.json';assert not out.exists();out.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report,indent=2))
