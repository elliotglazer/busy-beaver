"""Independent source/native review of Gamma0 filter core and output Well."""
from pathlib import Path
from functools import lru_cache
from collections import Counter
from datetime import datetime,timezone
import json,hashlib,copy,time
H=Path(__file__).resolve().parent;W=H.parents[2];E=W/'lanes/equality-seed/full-q-n-calculus';START=time.monotonic()
FP='83ffb03c6cda12a5d2b651518a6fb2c3b9ea0ddd176e22db99012baa5c60264d';WP='ef43807b65295cf67e65130609649a3f70fb3e06dc7a960292235e5272ff0963';AP='6a324cff301d9f8e5b3b0fcfba56d18e441a19b0521fe3ed9bed68c601d7c1ba';PP='65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c';OP='e5e0045fbab70e715dec771cb6f9c11e5865ee695d8cae7d46d1e56c7b5e0330'
def load(p,pin):
 raw=p.read_bytes();assert len(raw)<3*2**20 and hashlib.sha256(raw).hexdigest()==pin;return json.loads(raw)
CF=load(E/'native-c2-gamma0-filter-core-certificate.json',FP);CW=load(E/'native-c2-gamma0-output-well-certificate.json',WP);APC=load(E/'native-c2-gamma0-shared-app-certificate.json',AP);P=load(H/'native-neighborhood-probe-change-certificate.json',PP);OUT=load(E/'native-c2-gamma0-outer-alpha-certificate.json',OP)
OLD=load(H/'native-c2-whole-witness-coordinate-certificate.json','ca1fa0f1cd297eeab4814eeeb9a2a0543fc9a48359e423737a4147c50411cbad');SRC=load(H/'x0-full-definition-block-v1.json','07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f')
reader=H/'review_native_empty_relation_steps.py';assert hashlib.sha256(reader.read_bytes()).hexdigest()=='c4058807e8ae9eb19d45662e52bc4e8b84bca72ec5fa000e96040c2893cca9d1';env={'__file__':str(reader)};exec(compile(reader.read_text().split('SUBPIN=')[0],str(reader),'exec'),env);replay=env['ns']['replay']
T=[];pool={}
def mk(k,*a):
 key=(k,*a)
 if key not in pool:assert len(T)<20000;pool[key]=len(T);T.append(list(key))
 return pool[key]
def im(c,j):
 @lru_cache(None)
 def go(i):
  z=c['terms'][i]
  if z[0]=='NUM':v=mk(*z)
  else:assert z[0]in('I','R','Q');v=mk(z[0],go(z[1]),go(z[2]))
  return v
 return go(j)
F=mk('NUM',1);I=lambda a,b:mk('I',a,b);Q=lambda z,b:mk('Q',mk('NUM',z),b);N=lambda a:I(a,F);And=lambda a,b:N(I(a,N(b)))
def imp(i):assert T[i][0]=='I';return T[i][1:]
def both(i):
 m,f=imp(i);assert f==F;a,nb=imp(m);b,f=imp(nb);assert f==F;return a,b
def ex(i,z):
 q,f=imp(i);assert f==F and T[q][0]=='Q'and T[T[q][1]]==['NUM',z];b,f=imp(T[q][2]);assert f==F;return b
def allD(i,z):
 q=T[i];assert q[0]=='Q'and T[q[1]]==['NUM',z];return imp(q[2])
def gamma(c,root,labels):
 j=im(c,root);a,b,t,s=labels;d1,j=allD(j,a);d2,j=allD(j,b);wi,j=imp(j);dt,j=both(ex(j,t));ds,j=both(ex(j,s));wo,fil=both(j)
 return {'input_domain':d1,'input_support_domain':d2,'input_Well':wi,'output_domain':dt,'output_support_domain':ds,'output_Well':wo,'filter':fil}
old=gamma(OLD,6617,(12,21,22,23));actual=gamma(SRC,10767,(26,27,28,29))
assert old['output_Well']==im(OLD,6563)and old['filter']==im(OLD,6597)
assert actual['output_Well']==im(SRC,10037)and actual['filter']==im(SRC,10747)
@lru_cache(None)
def fv(i):
 z=T[i]
 if z[0]=='NUM':assert z[1]==1;return frozenset()
 if z[0]=='R':return frozenset(T[j][1]for j in z[1:])
 if z[0]=='I':return fv(z[1])|fv(z[2])
 assert z[0]=='Q';return fv(z[2])-{T[z[1]][1]}
def subst_free(root,x,y):
 @lru_cache(None)
 def go(i):
  if x not in fv(i):return i
  z=T[i]
  if z[0]=='R':return mk('R',*(mk('NUM',y)if T[j][1]==x else j for j in z[1:]))
  if z[0]=='I':return I(go(z[1]),go(z[2]))
  assert z[0]=='Q';q=T[z[1]][1]
  if q==x:return i
  assert q!=y,('capture',x,y,q);return mk('Q',z[1],go(z[2]))
 return go(root)
A=old['filter']
for x,y in ((17,24),(12,26),(22,28)):A=subst_free(A,x,y)
oldWell=subst_free(subst_free(old['output_Well'],22,28),23,29)
# Check these exact leaves really occur in the paid outer-alpha conclusion.
outerroot=next(s for s in OUT['templates']if s['name']==OUT['roots'][0]);_,outer=imp(im(OUT,outerroot['output']));temp={'terms':T};outerfields=gamma(temp,outer,(26,27,28,29));assert outerfields['filter']==A and outerfields['output_Well']==oldWell
# Recover actual source App matrix from the literal Gamma0 filter.
_,j=allD(actual['filter'],30);_,matrix=allD(j,31);lef,right=both(matrix);appT,ra=imp(lef);back,T2=imp(right);assert ra==back and appT==T2;appR,appA=both(ra)
assert [appT,appR,appA]==[im(SRC,j)for j in (10080,10098,10107)]
def oldD(v):return Q(2,I(mk('R',mk('NUM',1),mk('NUM',2)),mk('R',mk('NUM',v),mk('NUM',2))))
B=Q(30,I(oldD(30),Q(31,I(oldD(31),matrix))))
assert fv(A)==fv(B)=={1,24,26,28}and fv(oldWell)==fv(actual['output_Well'])=={1,28,29}
assert B!=actual['filter'] # old domains are deliberately retained
# Verify schema-instance endpoints are the six actual source matrix Apps.
for row,actualapp,oldid in [(24,appR,6579),(26,appA,6585),(28,appT,6569)]:
 oldapp=im(OLD,oldid)
 for x,y in ((17,24),(12,26),(22,28),(6,30),(7,31)):oldapp=subst_free(oldapp,x,y)
 instance=APC['instances'][str(row)]
 assert im(APC,instance['old'])==oldapp and im(APC,instance['actual'])==actualapp
replay(OUT)
def check(c,kind):
 assert time.monotonic()-START<25
 parent=APC if kind=='filter'else P;n=len(parent['templates']);wantpin=AP if kind=='filter'else PP
 assert c['parent_certificate_sha256']==wantpin and c['templates'][:n]==parent['templates']and c['terms'][:len(parent['terms'])]==parent['terms']and len(c['templates'])==n+1
 sc=c['templates'][-1];ts=c['terms'];assert not(sc['parameters']or sc['guards'])and c['roots']==[sc['name']]
 if kind=='filter':
  assert c['old_filter_source_term']==6597 and c['ultimate_actual_filter_source_term']==10747 and c['actual_gamma0_source_term']==10767
  assert sc['name']=='gamma0FilterToCanonicalAppsOldDomains'
  assert {k:im(c,j)for k,j in c['definitions'].items()}=={'OldAlignedGamma0Filter':A,'CanonicalAppsOldDomains':B}
  assert im(c,sc['output'])==I(A,B)
  calls=Counter((r['args'][0],ts[r['args'][1][0]][1])for r in sc['proof']if r['rule']=='CALL'and r['args'][0]in('gamma0AppRowToCanonical','gamma0CanonicalAppToRow'))
  assert calls==Counter({(name,z):1 for name in ('gamma0AppRowToCanonical','gamma0CanonicalAppToRow')for z in (24,26,28)})
 else:
  assert c['old_well_source_term']==6563 and c['actual_c2_source_term']==10037 and c['actual_gamma0_source_term']==10767
  assert sc['name']=='oldWell28Support29ToActual10037'
  assert {k:im(c,j)for k,j in c['definitions'].items()}=={'OldWell28Support29':oldWell,'ActualWell10037':actual['output_Well']}
  assert im(c,sc['output'])==I(oldWell,actual['output_Well']);calls={}
 for a,b in sc['disequalities']:assert ts[a][0]==ts[b][0]=='NUM'and type(ts[a][1])is int and type(ts[b][1])is int and ts[a][1]!=ts[b][1]
 assert all(r['rule']not in('HYP','SUBST','ALPHA','GATE','CODE_ALIAS_R00')for r in sc['proof'])
 done,sz,dp,ct=replay(c)
 return {'templates':len(done),'rows':len(sc['proof']),'guards':len(sc['disequalities']),'shared_App_calls':[[a,b,n]for(a,b),n in calls.items()]if calls else[],'tree_nodes':sz[sc['name']],'tree_depth':dp[sc['name']]}
results={'filter':check(CF,'filter'),'well':check(CW,'well')};neg=[]
for kind,c0 in [('filter',CF),('well',CW)]:
 for mode in ('wrong_endpoint','wrong_definition','wrong_source_id','new_rule','bad_GEN','bad_MP'):
  c=copy.deepcopy(c0);sc=c['templates'][-1]
  if mode=='wrong_endpoint':sc['output']=c['definitions'][next(iter(c['definitions']))]
  elif mode=='wrong_definition':k=list(c['definitions']);c['definitions'][k[1]]=c['definitions'][k[0]]
  elif mode=='wrong_source_id':c['actual_gamma0_source_term']=6617
  elif mode=='new_rule':sc['proof'][0]['rule']='AXIOM'
  elif mode=='bad_GEN':next(r for r in sc['proof']if r['rule']=='GEN')['args'][1]=len(sc['proof'])
  else:
   j,r=next((j,r)for j,r in enumerate(sc['proof'])if r['rule']=='MP');r['args'][0]=j
  try:check(c,kind)
  except (AssertionError,KeyError,IndexError,ValueError,TypeError):neg.append(kind+' '+mode)
  else:raise AssertionError((kind,mode))
 for idx in (0,len(c0['templates'][-1]['disequalities'])//2,len(c0['templates'][-1]['disequalities'])-1):
  c=copy.deepcopy(c0);del c['templates'][-1]['disequalities'][idx]
  try:replay(c)
  except (AssertionError,KeyError,IndexError,ValueError,TypeError):neg.append(kind+' missing guard '+str(idx))
  else:raise AssertionError((kind,idx))
for name in ('gamma0AppRowToCanonical','gamma0CanonicalAppToRow'):
 c=copy.deepcopy(CF);sc=c['templates'][-1];row=next(r for r in sc['proof']if r['rule']=='CALL'and r['args'][0]==name);labels={tuple(t):i for i,t in enumerate(c['terms'])};row['args'][1][0]=labels['NUM',5]
 try:replay(c)
 except (AssertionError,KeyError,IndexError,ValueError,TypeError):neg.append('filter illegal App guard '+name)
 else:raise AssertionError(name)
assert time.monotonic()-START<25
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'INDEPENDENT_GAMMA0_FILTER_AND_WELL_PASS','filter_sha256':FP,'well_sha256':WP,'source_old_gamma0':6617,'source_actual_gamma0':10767,'old_filter':6597,'actual_filter':10747,'actual_Well':10037,'results':results,'negative_controls':neg,'seconds':time.monotonic()-START,'checker_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'scope':'Filter canonical App matrix with old domains retained, and exact output Well conversion. No complete Gamma0/P/U theorem.'}
out=H/'gamma0-filter-and-well-independent-check.json';assert not out.exists();out.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report,indent=2))
