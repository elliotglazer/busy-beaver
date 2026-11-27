"""Pinned source and failure checks for exact C3 TotalUnique input leaf."""
from pathlib import Path
from functools import lru_cache
from datetime import datetime,timezone
import json,hashlib,copy,time
H=Path(__file__).resolve().parent;START=time.monotonic()
CP='5c592afccdfb572f4fe0168e6ad4c414aaa3a3b9ec452e997eba1cc2d7691e47';PP='65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c';WP='cbfbe4a088cc0a1b9f44805953fd80bfd9ab24bf8321e9ebe2c645d6b5682e44';XP='07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f'
def load(n,p):
 raw=(H/n).read_bytes();assert len(raw)<3*2**20 and hashlib.sha256(raw).hexdigest()==p;return json.loads(raw)
C=load('native-c3-canonical-total-input-certificate.json',CP);P=load('native-neighborhood-probe-change-certificate.json',PP);W=load('native-c3-whole-witness-coordinate-certificate.json',WP);X=load('x0-full-definition-block-v1.json',XP)
reader=H/'review_native_empty_relation_steps.py';assert hashlib.sha256(reader.read_bytes()).hexdigest()=='c4058807e8ae9eb19d45662e52bc4e8b84bca72ec5fa000e96040c2893cca9d1';env={'__file__':str(reader)};exec(compile(reader.read_text().split('SUBPIN=')[0],str(reader),'exec'),env);replay=env['ns']['replay']
def ops(c):
 t=c['terms'];f=next(j for j,z in enumerate(t)if z==['NUM',1])
 def imp(j):assert t[j][0]=='I';return t[j][1:]
 def both(j):a,z=imp(j);assert z==f;a,nb=imp(a);b,z=imp(nb);assert z==f;return a,b
 def allD(j,label):assert t[j][0]=='Q'and t[t[j][1]]==['NUM',label];return imp(t[j][2])
 def exD(j,label):q,z=imp(j);assert z==f and t[q][0]=='Q'and t[t[q][1]]==['NUM',label];a,z=imp(t[q][2]);assert z==f;return both(a)
 return imp,both,allD,exD
xi,xb,xa,xe=ops(X);wi,wb,wa,we=ops(W)
j=X['roots']['X0Inverse_X17'];dguards=[];tguards=[]
for z in (19,20,21,22):
 d,j=xa(j,z);dguards.append(d)
 if z in (20,22):
  for _ in range(4 if z==20 else 3):a,j=xi(j);tguards.append(a)
xbj,xout=xi(j);assert (xbj,xout)==(13761,14002)
newfun,_=xb(xbj);_,newt=xb(newfun)
sc0=next(s for s in W['templates']if s['name']=='c3_emptySourceHasTypedUInverseWitnessFixed');prem,_=wi(sc0['output']);ec,wbj=wb(prem);oldfun,_=wb(wbj);_,oldt=wb(oldfun)
assert (ec,wbj,oldt,newt)==(30834,33628,33594,13752)
xd,tail=xa(newt,23);xs,tail=xi(tail);xed,tail=xe(tail,24);xapp,tail=xb(tail);xud,tail=xa(tail,25);xapp2,xnb=xi(tail)
wd,tail=wa(oldt,6);ws,tail=wi(tail);wed,tail=we(tail,7);wapp,tail=wb(tail);wud,tail=wa(tail,13);wapp2,wnb=wi(tail)
assert (xs,xapp,xapp2,xnb,ws,wapp,wapp2,wnb)==(13665,1374,13722,13737,30831,33566,33579,31946)
# These exact source subtrees bind source/target argument order. No cast is a proof.
def fvs(c,j):
 ts=c['terms']
 @lru_cache(None)
 def go(i):
  z=ts[i]
  if z[0]=='NUM':assert z[1]==1;return frozenset()
  if z[0]=='R':return frozenset(ts[k][1]for k in z[1:])
  if z[0]=='I':return go(z[1])|go(z[2])
  assert z[0]=='Q';return go(z[2])-{ts[z[1]][1]}
 return go(j)
assert fvs(X,xs)=={1,17,23}and fvs(X,xapp)=={1,21,23,24}and fvs(X,xapp2)=={1,21,23,25}and fvs(X,xnb)=={24,25}
assert fvs(W,ws)=={1,17,6}and fvs(W,wapp)=={1,21,6,7}and fvs(W,wapp2)=={1,21,6,13}and fvs(W,wnb)=={7,13}
def exact_nb(c,root,probe,a,b):
 ts=c['terms'];ix={tuple(z):i for i,z in enumerate(ts)};F=ix['NUM',1]
 def node(k,*v):return ix[k,*v]
 def neg(v):return node('I',v,F)
 def conj(a,b):return neg(node('I',a,neg(b)))
 def iff(a,b):return conj(node('I',a,b),node('I',b,a))
 p=ix['NUM',probe];a=ix['NUM',a];b=ix['NUM',b]
 return root==conj(node('Q',p,iff(node('R',a,p),node('R',b,p))),node('Q',p,iff(node('R',p,a),node('R',p,b))))
assert exact_nb(X,xnb,4096,25,24)and exact_nb(W,wnb,100,13,7)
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
 old=im(W,oldt);new=im(X,newt);s=c['templates'][-1]
 assert c['definitions']=={'CanonicalC3Total21X17':new,'OldInverseTotal21X17':old}
 assert c['roots']==[s['name']]and s['name']=='canonicalC3Total21X17ToOldInverseTotal'and s['output']==pool['I',new,old]and not(s['parameters']or s['guards'])
 assert fvs(c,old)==fvs(c,new)=={1,17,21}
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
 assert len(s['disequalities'])==158
 for a,b in s['disequalities']:assert ts[a][0]==ts[b][0]=='NUM'and ts[a][1]!=ts[b][1]
 assert not any(r['rule']in('HYP','SUBST','ALPHA','CODE_ALIAS_R00','GATE')for r in s['proof'])
 done,sz,dp,ct=replay(c)
 return {'templates':len(done),'rows':len(s['proof']),'guards':158,'free_labels':[1,17,21],'binding_profile_nodes':len(dbpool),'tree_nodes':sz[s['name']],'tree_depth':dp[s['name']]}
result=check(C);neg=[]
for mode in ['wrong_direction','bare_target','wrong_source_field','wrong_target_field','graph21_to20','uniqueness25_to24','source17_to19','universal23_to22','chosen_existential24_to23','HYP','bad_Alpha','GEN_capture','self_MP','missing_probe_parent']:
 c=copy.deepcopy(C);t=c['terms'];pool={tuple(z):i for i,z in enumerate(t)};sc=c['templates'][-1];d=c['definitions']
 if mode=='wrong_direction':sc['output']=d['CanonicalC3Total21X17']
 elif mode=='bare_target':sc['output']=d['OldInverseTotal21X17']
 elif mode=='wrong_source_field':d['CanonicalC3Total21X17']=d['OldInverseTotal21X17']
 elif mode=='wrong_target_field':d['OldInverseTotal21X17']=d['CanonicalC3Total21X17']
 elif mode=='graph21_to20':t[pool['NUM',21]]=['NUM',20]
 elif mode=='uniqueness25_to24':t[pool['NUM',25]]=['NUM',24]
 elif mode=='source17_to19':t[pool['NUM',17]]=['NUM',19]
 elif mode=='universal23_to22':t[pool['NUM',23]]=['NUM',22]
 elif mode=='chosen_existential24_to23':t[pool['NUM',24]]=['NUM',23]
 elif mode=='HYP':sc['proof'][0]['rule']='HYP'
 elif mode=='bad_Alpha':next(r for r in sc['proof']if r['rule']=='CALL'and'Alpha'in r['args'][0])['args'][1][0]=pool['NUM',21]
 elif mode=='GEN_capture':next(r for r in sc['proof']if r['rule']=='GEN')['args'][0]=pool['NUM',19]
 elif mode=='missing_probe_parent':del c['templates'][96]
 else:
  j,r=next((j,r)for j,r in enumerate(sc['proof'])if r['rule']=='MP');r['args'][0]=j
 try:check(c)
 except (AssertionError,KeyError,IndexError,ValueError,TypeError,StopIteration):neg.append(mode)
 else:raise AssertionError(mode)
for i in (0,1,13,26,39,52,65,78,91,104,117,130,143,156,157):
 c=copy.deepcopy(C);del c['templates'][-1]['disequalities'][i]
 try:replay(c)
 except (AssertionError,KeyError,IndexError,ValueError,TypeError):neg.append('missing_guard_'+str(i))
 else:raise AssertionError(i)
assert time.monotonic()-START<25
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'C3_CANONICAL_TOTAL_SOURCE_AND_NATIVE_PASS_PENDING_INDEPENDENT_REVIEW','certificate_sha256':CP,'checker_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'result':result,'source':{'canonical_TotalUnique':newt,'old_TotalUnique':oldt,'canonical_source_Apps_Nb':[xs,xapp,xapp2,xnb],'old_source_Apps_Nb':[ws,wapp,wapp2,wnb],'canonical_members':[23,24,25],'old_members':[6,7,13],'C3_domain_guards':dguards,'C3_typing_guards':tguards},'negative_controls':neg,'seconds':time.monotonic()-START,'scope':'Only canonical TotalUnique13752 to relocated33594, graph21/source17, same chosen output in uniqueness Nb. Full Bij/C3 remain open. Native proof, not a Lean/kernel closure claim.'}
out=H/'native-c3-canonical-total-input-check.json';assert not out.exists();out.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report,indent=2))
