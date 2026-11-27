"""Independent C1 composition output App review."""
from pathlib import Path
from functools import lru_cache
from collections import Counter
from datetime import datetime,timezone
import ast,copy,json,hashlib,time
START=time.monotonic();H=Path(__file__).resolve().parent;W=H.parents[2];K=W/'lanes/k-schema/viable-alternative'
CP='81e30fb2892303a5947e6ac4ea74237f1150fb661434da1da2df6c6265f4b1c6';SP='07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f';OP='4ff4d4064fb41f21e6b4ca360881751c964aeec0e96ad37a9a7103c3f57c3c86';PP='65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c'
def load(p,pin):
 raw=p.read_bytes();assert len(raw)<=3*1048576 and hashlib.sha256(raw).hexdigest()==pin;return json.loads(raw)
C=load(K/'native-c1-canonical-range-input-certificate.json',CP);S=load(K/'x0-full-definition-block-v1.json',SP);O=load(K/'native-c1-whole-witness-coordinate-certificate.json',OP);P=load(K/'native-neighborhood-probe-change-certificate.json',PP)
assert len(C['templates'])==98 and C['templates'][:97]==P['templates']and C['terms'][:len(P['terms'])]==P['terms']and C['source_pin']==P['source_pin']
ct=[];pool={};bt=[];bp={}
u=H/'check-native-actual-c2-constant-edge-independent.py';assert hashlib.sha256(u.read_bytes()).hexdigest()=='b0628b645f966ba14a218e24766edd2e490e5dcb879f9b115598949196f07711'
names={'mk','canon','imp','conj','allguard','exists','bind','db','fv','bound'}
exec(compile(ast.Module(body=[n for n in ast.parse(u.read_text()).body if isinstance(n,ast.FunctionDef)and n.name in names],type_ignores=[]),str(u),'exec'))
num=lambda n:mk('NUM',n);F=num(1);i=lambda a,b:mk('I',a,b);q=lambda x,a:mk('Q',num(x),a);neg=lambda a:i(a,F);And=lambda a,b:neg(i(a,neg(b)));R=lambda x,y:mk('R',num(x),num(y))
cm=canon(C['terms']);sm=canon(S['terms']);om=canon(O['terms'])

CP='283f6fc73a1fd3a83e057e2c1df18cadda26b619f7e534e41e4b35171af9090f';C=load(K/'native-c1-compose-output-app-certificate.json',CP);cm=canon(C['terms'])
assert len(C['templates'])==99 and C['templates'][:97]==P['templates'] and C['terms'][:len(P['terms'])]==P['terms']
assert C['parent_certificate_sha256']==PP and C['source_witness_sha256']==OP and C['full_x0_sha256']==SP
# Read Compose from both whole supplied/existential outputs, not a definitions key.
j=sm[S['roots']['X0Composition_X17']]
for row,sup,n in ((19,20,4),(21,22,4),(23,24,3),(25,26,3)):
 _,j=allguard(j,row);_,j=allguard(j,sup)
 for _ in range(n):_,j=imp(j)
_,output=imp(j);assert output==sm[9426]
_,j=conj(exists(output,27));_,j=conj(exists(j,28))
for expected in (2210,7079,9325):field,j=conj(j);assert field==sm[expected]
nfun,ncompose=conj(j);assert nfun==sm[9385] and ncompose==sm[9402]
os=next(s for s in O['templates']if s['name']=='c1Coordinates_emptySourceHasTypedUCompositionWitnessFixed');_,oldout=imp(om[os['output']]);_,j=conj(exists(oldout,27));oldbundle,graphs=conj(exists(j,28));ofun,ocompose=conj(graphs)
assert ofun==om[34205] and ocompose==om[32530]
def compparts(j,x,y,z,h,f,g):
 dx,j=allguard(j,x);dy,matrix=allguard(j,y);fw,bw=conj(matrix);ah,ex=imp(fw);assert imp(bw)==(ex,ah)
 dz,pair=conj(exists(ex,z));af,ag=conj(pair)
 def app(k,row,args):
  nq,ff=imp(k);assert ff==F and ct[nq][0]=='Q';b=ct[ct[nq][1]][1];body,ff=imp(ct[nq][2]);assert ff==F
  d,rest=conj(body);member,pp=conj(rest);assert member==R(row,b) and fv(d)=={1,b} and fv(pp)=={1,b}|set(args)
  assert fv(k)=={1,row}|set(args);return b
 bh,bf,bg=app(ah,h,(x,y)),app(af,f,(x,z)),app(ag,g,(z,y))
 assert fv(dx)=={1,x} and fv(dy)=={1,y} and fv(dz)=={1,z}
 return {'AppH':ah,'AppF':af,'AppG':ag,'MidDomain':dz,'Matrix':matrix,'PairBinders':[bh,bf,bg]}
a=compparts(ocompose,6,7,33,27,23,25);b=compparts(ncompose,29,30,31,27,23,25)
for k,oi,ni in [('AppH',6569,2277),('AppF',30891,2933),('AppG',32512,2770),('MidDomain',30840,1006)]:assert a[k]==om[oi] and b[k]==sm[ni]
assert a['PairBinders']==[5,5,5] and b['PairBinders']==[31,32,32]
v=H/'check-native-actual-c2-witness-support-independent.py';assert hashlib.sha256(v.read_bytes()).hexdigest()=='6ef998fe5a1434b439d65aad2fd700f6275b8634fcb0335caf3cdc30ff9fa586'
exec(compile(ast.Module(body=[n for n in ast.parse(v.read_text()).body if isinstance(n,ast.FunctionDef)and n.name=='substitute_free'],type_ignores=[]),str(v),'exec'))
oldapp=substitute_free(substitute_free(a['AppH'],6,29),7,30);newapp=b['AppH']
assert not({29,30}&bound(a['AppH'])) and fv(oldapp)==fv(newapp)=={1,27,29,30} and db(oldapp)==db(newapp)
assert {k:cm[v]for k,v in C['definitions'].items()}=={'OldOutputApp27_29_30':oldapp,'LiteralCanonicalComposeApp2277':newapp}
names=['c1ComposeOutputAppOldToCanonical','c1ComposeOutputAppCanonicalToOld'];assert C['roots']==names
for sc,name,left,right,rows,guards in zip(C['templates'][-2:],names,[oldapp,newapp],[newapp,oldapp],[6215,6196],[81,77]):
 assert sc['name']==name and not sc['parameters'] and not sc['guards'] and cm[sc['output']]==i(left,right)
 assert len(sc['proof'])==rows and len(sc['disequalities'])==guards
 for x,y in sc['disequalities']:assert C['terms'][x][0]==C['terms'][y][0]=='NUM' and C['terms'][x][1]!=C['terms'][y][1]
 assert not any(r['rule']in('GATE','HYP','CODE_ALIAS_R00')for r in sc['proof'])
rp=H/'check-native-library-q218.py';RP='b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750';assert hashlib.sha256(rp.read_bytes()).hexdigest()==RP
body=[]
for st in ast.parse(rp.read_text()).body:
 if isinstance(st,ast.Assign)and isinstance(st.targets[0],ast.Tuple):break
 body.append(st)
env={'__file__':str(rp)};exec(compile(ast.Module(body=body,type_ignores=[]),str(rp),'exec'),env);replay=env['ns']['replay'];done,_,_,_=replay(C);assert len(done)==99
negative=[]
def reject(c,label):
 assert time.monotonic()-START<25
 try:replay(c)
 except(AssertionError,KeyError,IndexError,TypeError,ValueError):negative.append(label)
 else:raise AssertionError(('corruption accepted',label))
for idx in (97,98):
 for k in (0,20,40,60):
  c=copy.deepcopy(C);del c['templates'][idx]['disequalities'][k];reject(c,str(idx)+'_missing_guard'+str(k))
 for mode in ('reverse','drop_antecedent','original_member_endpoint','full_Compose_claim','HYP','unpaid_SUBST','selfMP','GEN_forward','GEN_graph_label','probe_reverse'):
  c=copy.deepcopy(C);sc=c['templates'][idx];ts=c['terms'];ix={tuple(t):j for j,t in enumerate(ts)}
  def term(*z):
   if z not in ix:ix[z]=len(ts);ts.append(list(z))
   return ix[z]
  @lru_cache(None)
  def put(j):
   t=ct[j];return term(*t)if t[0]in('NUM','VAR')else term(t[0],put(t[1]),put(t[2]))
  if mode=='reverse':sc['output']=c['templates'][195-idx]['output']
  elif mode=='drop_antecedent':sc['output']=put(newapp if idx==97 else oldapp)
  elif mode=='original_member_endpoint':sc['output']=put(i(a['AppH'],newapp)if idx==97 else i(newapp,a['AppH']));sc['proof'][sc['endpoint']]['formula']=sc['output']
  elif mode=='full_Compose_claim':sc['output']=put(i(ocompose,ncompose));sc['proof'][sc['endpoint']]['formula']=sc['output']
  elif mode=='HYP':sc['proof'][0]['rule']='HYP'
  elif mode=='unpaid_SUBST':sc['proof'][0]['rule']='SUBST'
  elif mode=='selfMP':j,r=next((j,r)for j,r in enumerate(sc['proof'])if r['rule']=='MP');r['args'][0]=j
  elif mode=='GEN_forward':next(r for r in sc['proof']if r['rule']=='GEN')['args'][1]=len(sc['proof'])
  elif mode=='GEN_graph_label':next(r for r in sc['proof']if r['rule']=='GEN')['args'][0]=term('NUM',27)
  else:
   r=next(r for r in sc['proof']if r['rule']=='CALL'and r['args'][0]in('neighborhoodProbe100To4096','neighborhoodProbe4096To100'));r['args'][0]='neighborhoodProbe4096To100'if r['args'][0]=='neighborhoodProbe100To4096'else'neighborhoodProbe100To4096'
  reject(c,str(idx)+'_'+mode)
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'INDEPENDENT_C1_COMPOSE_OUTPUT_APP_PASS','certificate_sha256':CP,'checker_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'reader_sha256':RP,'source_sha256':SP,'whole_witness_sha256':OP,'templates':len(done),'literal_parent_templates':97,'old_Fun_Compose':[34205,32530],'canonical_Fun_Compose':[9385,9402],'old_apps':[6569,30891,32512],'canonical_apps':[2277,2933,2770],'compose_roles':{'output':27,'first':23,'second':25},'free_labels':[1,27,29,30],'local_member_alignment':[[6,29],[7,30]],'rows':[6215,6196],'guards':[81,77],'negative_controls':negative,'seconds':time.monotonic()-START,'scope':'Exact bidirectional output-App at fixed new free members29/30 only; outer6/7 alpha, whole Compose, Fun, P/U and kernel claims remain separate.'}
assert report['seconds']<25
out=H/'c1-compose-output-app-independent-check.json';assert not out.exists();out.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report))
