"""Independent every-row reconstruction and exact U input Well review."""
from pathlib import Path
from functools import lru_cache
from collections import Counter
from datetime import datetime,timezone
import ast,copy,hashlib,json,time
START=time.monotonic();H=Path(__file__).resolve().parent;W=H.parents[2];K=W/'lanes/k-schema/viable-alternative';E=W/'lanes/equality-seed/full-q-n-calculus';M=W/'lanes/q-machine/viable-alternative'
CP='516eda7541ff4751c5f7db988c6ca1a2f28b13edd940b861502d410e5bb2bf71';OP='1bc77186dd6c655491d1b33eb90f9d4b963809fbbcfef419d21a8a2117f60597';SP='07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f';PP='65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c';LP='d8c9ce30ee43a83a696dc645960584a84c5e8a29a5d1c0a3e751a51d1db8c535'
def load(p,pin):
 raw=p.read_bytes();assert len(raw)<=3*1048576 and hashlib.sha256(raw).hexdigest()==pin;return json.loads(raw)
C=load(M/'native-u-input-well24support25-certificate.json',CP);O=load(E/'native-c2-shared-well26support27-v2-certificate.json',OP);S=load(K/'x0-full-definition-block-v1.json',SP);P=load(K/'native-neighborhood-probe-change-certificate.json',PP);L=load(M/'native-old-u-four-outer-linked-certificate.json',LP)
for data in(C,O):assert len(data['templates'])==99 and data['templates'][:97]==P['templates']and data['terms'][:len(P['terms'])]==P['terms']and data['source_pin']==P['source_pin']
ct=[];pool={};bt=[];bp={}
u=H/'check-native-actual-c2-constant-edge-independent.py';assert hashlib.sha256(u.read_bytes()).hexdigest()=='b0628b645f966ba14a218e24766edd2e490e5dcb879f9b115598949196f07711'
names={'mk','canon','imp','conj','allguard','exists','bind','db','fv','bound'}
exec(compile(ast.Module(body=[n for n in ast.parse(u.read_text()).body if isinstance(n,ast.FunctionDef)and n.name in names],type_ignores=[]),str(u),'exec'))
num=lambda n:mk('NUM',n);F=num(1);i=lambda a,b:mk('I',a,b);q=lambda x,a:mk('Q',num(x),a);neg=lambda a:i(a,F);And=lambda a,b:neg(i(a,neg(b)));R=lambda x,y:mk('R',num(x),num(y))
cm=canon(C['terms']);sm=canon(S['terms']);om=canon(O['terms']);lm=canon(L['terms'])
sigma={24:33,25:34,26:24,27:25,28:26,29:27,30:28,31:29,32:30,33:31,34:32}
assert set(sigma)==set(sigma.values())and len(sigma)==11 and C['finite_label_permutation']=={str(k):v for k,v in sigma.items()}
assert all(sigma.get(t[1],t[1])==t[1]for t in P['terms']if t[0]=='NUM')
# Structural source reconstruction of all terms, with no semantic renaming rule.
trans=[]
for t in O['terms']:
 if t[0]=='NUM':trans.append(num(sigma.get(t[1],t[1])))
 elif t[0]=='VAR':trans.append(mk(*t))
 else:trans.append(mk(t[0],trans[t[1]],trans[t[2]]))
oldnames=['oldWell26Support27ToActual9850','actual9850ToOldWell26Support27'];newnames=['oldWell24Support25ToActual9788','actual9788ToOldWell24Support25'];nm=dict(zip(oldnames,newnames))
def schema_form(sc,tm,names):
 out=copy.deepcopy(sc);out['name']=names.get(sc['name'],sc['name']);out['parameters']=[tm[x]for x in sc['parameters']];out['output']=tm[sc['output']]
 for key in('guards','disequalities'):out[key]=[[tm[x]for x in pair]for pair in sc[key]]
 for rr in out['proof']:
  rr['formula']=tm[rr['formula']];args=rr['args'];r=rr['rule']
  if r=='CALL':rr['args']=[names.get(args[0],args[0]),[tm[x]for x in args[1]],args[2]]
  elif r=='GEN':rr['args']=[tm[args[0]],args[1]]
  elif r=='MP':pass
  elif r=='R8':rr['args']=[*[tm[x]for x in args[:4]],args[4]]
  else:assert r in('H1','H2','H3','H4','H5','H6','SYM','GATE_Q218');rr['args']=[tm[x]for x in args]
 return out
for old,new in zip(O['templates'][97:],C['templates'][97:]):assert schema_form(old,trans,nm)==schema_form(new,cm,{})
assert C['roots']==newnames and C['source_certificate_sha256']==OP and C['source_outer_alpha_sha256']==LP
# Recover both exact Well antecedents from the actual outer-U outputs.
j=sm[S['roots']['X0Constant_X17']]
for z in(19,20,21):_,j=allguard(j,z)
for _ in range(5):_,j=imp(j)
_,j=conj(exists(j,22));_,j=conj(exists(j,23));_,j=conj(j);_,j=conj(j);au,_=conj(j);assert au==sm[13199]
ou=imp(lm[L['output']])[1];assert ou==lm[L['definitions']['OuterAlignedOldU']]
def inputwell(j):
 _,j=allguard(j,24);_,j=allguard(j,25);well,rest=imp(j);return well,rest
actual,_=inputwell(au);old,_=inputwell(ou);assert actual==sm[9788]and old==lm[947]==lm[L['definitions']['AlignedOldWellS']]
assert old==trans[O['definitions']['OldWell26Support27']]and actual==trans[O['definitions']['ActualWell9850']]
assert {k:cm[v]for k,v in C['definitions'].items()}=={'OldWell24Support25':old,'ActualWell9788':actual}
assert fv(old)==fv(actual)=={1,24,25}and db(old)==db(actual)
def well_parts(j,labels):
 ds=[]
 for z in labels:d,j=allguard(j,z);assert fv(d)=={1,z};ds.append(d)
 ant,res=imp(j);mem,pair=conj(ant);sx,sy=conj(res);p,x,y=labels
 assert mem==R(24,p)and(sx,sy)==(R(25,x),R(25,y))and fv(pair)=={1,p,x,y}
 return ds,j,ant,res
ods,omat,oa,orr=well_parts(old,[5,6,7]);nds,nmat,na,nrr=well_parts(actual,[26,27,28])
for sc,left,right,rows in zip(C['templates'][97:],[old,actual],[actual,old],[8750,8744]):
 assert not sc['parameters']and not sc['guards']and cm[sc['output']]==i(left,right)and len(sc['proof'])==rows and len(sc['disequalities'])==109
 for a,b in sc['disequalities']:assert C['terms'][a][0]==C['terms'][b][0]=='NUM'and C['terms'][a][1]!=C['terms'][b][1]
rp=H/'check-native-library-q218.py';RP='b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750';assert hashlib.sha256(rp.read_bytes()).hexdigest()==RP
body=[]
for st in ast.parse(rp.read_text()).body:
 if isinstance(st,ast.Assign)and isinstance(st.targets[0],ast.Tuple):break
 body.append(st)
env={'__file__':str(rp)};exec(compile(ast.Module(body=body,type_ignores=[]),str(rp),'exec'),env);replay=env['ns']['replay'];done,sizes,depths,counts=replay(C);assert len(done)==99 and not counts.get('CODE_ALIAS_R00',0)
negative=[]
def reject(b,label):
 assert time.monotonic()-START<25
 try:replay(b)
 except(AssertionError,KeyError,IndexError,TypeError,ValueError):negative.append(label)
 else:raise AssertionError(('corruption accepted',label))
for off in(-2,-1):
 for g in(0,18,36,54,72,90,108):
  bad=copy.deepcopy(C);del bad['templates'][off]['disequalities'][g];reject(bad,str(off)+'_missing_guard_'+str(g))
 for mode in('reverse_endpoint','stale_CALL','wrongGEN','wrongSYM','openHYP','selfMP'):
  bad=copy.deepcopy(C);sc=bad['templates'][off];ix={tuple(t):j for j,t in enumerate(bad['terms'])}
  if mode=='reverse_endpoint':sc['output']=C['templates'][-1 if off==-2 else -2]['output']
  elif mode=='stale_CALL':next(r for r in sc['proof']if r['rule']=='CALL')['args'][0]=oldnames[0]
  elif mode=='wrongGEN':next(r for r in sc['proof']if r['rule']=='GEN')['args'][0]=ix['NUM',24]
  elif mode=='wrongSYM':next(r for r in sc['proof']if r['rule']=='SYM')['args'].reverse()
  elif mode=='openHYP':sc['proof'][0]['rule']='HYP'
  else:
   j,r=next((j,r)for j,r in enumerate(sc['proof'])if r['rule']=='MP');r['args'][0]=j
  reject(bad,str(off)+'_'+mode)
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'INDEPENDENT_U_INPUT_WELL_RECONSTRUCTION_PASS','certificate_sha256':CP,'checker_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'reader_sha256':RP,'source_shared_Well_sha256':OP,'source_sha256':SP,'old_outer_link_sha256':LP,'templates':len(done),'literal_parent_templates':97,'every_rebuilt_row_compared':17494,'finite_permutation':sigma,'exact_Well_fields':{'old_outer':947,'actual_U':9788},'free_labels':[1,24,25],'Well_binders':{'old':[5,6,7],'actual':[26,27,28]},'root_rows':[8750,8744],'root_guards':109,'negative_controls':negative,'seconds':time.monotonic()-START,'scope':'Both exact U input Well implications, from checked finite proof reconstruction. No general equivariance, P conversion or whole U closure.'}
assert report['seconds']<25
out=H/'u-input-well24-support25-independent-check.json';assert not out.exists();out.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report))
