"""Independent source, native-child and linked-DAG audit of reverse U-input Gamma4."""
from pathlib import Path
from functools import lru_cache
from collections import Counter
from datetime import datetime,timezone
import ast,copy,json,hashlib,time
H=Path(__file__).resolve().parent
seed=H/'check-gamma0-shared-app-independent.py'
assert hashlib.sha256(seed.read_bytes()).hexdigest()=='1f7f211d29bdc9971e1f078cfb54e0f85a45f2db488cda7c979299d642bc8b38'
# Only the accepted source decoding prefix; no producer or old tests execute.
body=[]
for st in ast.parse(seed.read_text(encoding='utf-8-sig')).body:
 if isinstance(st,ast.Assign) and any(isinstance(t,ast.Name) and t.id=='a' for t in st.targets):break
 body.append(st)
exec(compile(ast.Module(body=body,type_ignores=[]),str(seed),'exec'),globals())

QDIR=W/'lanes/q-machine/viable-alternative';PIN='1c501f2a0e1f043a650fd3739a4fec45cd47f77e0a7c1bf0d9655951b10b2ea7'
C=load(QDIR/'native-u-ps-gamma4-reverse-certificate.json',PIN);cm=canon(C['terms'])
assert len(C['templates'])==98 and C['templates'][:97]==P['templates'] and C['terms'][:len(P['terms'])]==P['terms'] and C['parent_certificate_sha256']==PP
# Recover both U occurrences from the actual same-witness payload, then the
# universal S-side P guards. This distinguishes P(S) from the output P(T).
j=sm[S['roots']['X0Constant_X17']]
for z in (19,20,21):_,j=allguard(j,z)
for _ in range(5):_,j=imp(j)
_,j=conj(exists(j,22));_,j=conj(exists(j,23));_,j=conj(j);_,j=conj(j);nu,_=conj(j);assert nu==sm[13199]
sc0=next(s for s in O['templates']if s['name']=='c2Coordinates_emptySourceHasTypedUConstantMapWitnessFixed')
_,j=imp(om[sc0['output']]);_,j=conj(exists(j,22));payload,_=conj(exists(j,23));_,j=conj(payload);_,j=conj(j);_,j=conj(j);ou,_=conj(j);assert ou==om[18676]
def uparts(j,ls):
 d1,j=allguard(j,ls[0]);d2,j=allguard(j,ls[1]);well,j=imp(j);ps,ex=imp(j)
 _,j=conj(exists(ex,ls[2]));_,j=conj(exists(j,ls[3]));wt,j=conj(j);pt,un=conj(j)
 return ps,pt,well,wt,un
nps,npt,_,_,_=uparts(nu,(24,25,26,27));ops,opt,_,_,_=uparts(ou,(40,41,42,43))
assert (nps,npt,ops)==(sm[12236],sm[13164],om[7436])
def pparts(j,x,y):
 _,j=allguard(j,x);_,j=allguard(j,y);well,j=imp(j);sub,p0=imp(j);gs=[];j=p0
 for _ in range(10):g,j=conj(j);gs.append(g)
 gs.append(j);return p0,gs,well,sub
np0,ng,_,_=pparts(nps,26,27);op0,og,_,_=pparts(ops,17,20);tp0,tg,_,_=pparts(npt,28,29)
assert np0==sm[12230] and op0==om[7385] and tp0==sm[13158]
assert ng==[sm[x]for x in (11524,11556,11727,11767,11794,11828,11894,11934,12038,12144,12200)]
assert og[4]==om[6798] and tg[4]==sm[12722] and ng[4]==sm[11794]
# Independent capture-avoiding substitution on the shared constructor DAG.
# It uses the agreed least-above-all-labels fresh convention, not NUM replacement.
@lru_cache(None)
def labs(j):
 t=ct[j]
 if t[0]=='NUM':assert t[1]==1;return frozenset()
 if t[0]=='R':return frozenset(ct[x][1]for x in t[1:])
 if t[0]=='I':return labs(t[1])|labs(t[2])
 assert t[0]=='Q';return labs(t[2])|{ct[t[1]][1]}
captures=[]
@lru_cache(None)
def safe(j,x,y):
 t=ct[j]
 if x==y or t[0]=='NUM':return j
 if t[0]=='R':return mk('R',*[num(y if ct[v][1]==x else ct[v][1])for v in t[1:]])
 if t[0]=='I':return i(safe(t[1],x,y),safe(t[2],x,y))
 assert t[0]=='Q';z=ct[t[1]][1];b=t[2]
 if z==x or x not in fv(b):return j
 if z!=y:return q(z,safe(b,x,y))
 fresh=1+max({x,y}|set(labs(b)));assert fresh not in labs(b) and fresh not in (x,y)
 captures.append((x,y,z,fresh));return q(fresh,safe(safe(b,z,fresh),x,y))
alignedp0=safe(op0,17,26);j=alignedp0
for _ in range(4):_,j=conj(j)
aligned=conj(j)[0];local=safe(og[4],17,26);actual=ng[4]
assert aligned==local and fv(aligned)==fv(actual)=={1,26}
assert aligned==substitute_free(og[4],17,26)
assert {k:cm[v]for k,v in C['definitions'].items()}=={'ActualUPSourceGamma4':actual,'AlignedOldGamma4At26':aligned}
assert C['actual_U_source_term']==13199 and C['actual_PS_source_term']==12236 and C['actual_P0_source_term']==12230 and C['actual_Gamma4_source_term']==11794
assert C['old_P_source_term']==7436 and C['old_P0_source_term']==7385 and C['old_Gamma4_source_term']==6798
assert C['old_witness_sha256']==OP and C['definition_source_sha256']==SP
# Independently decode the full typed equality-filter, including neighborhood
# equality's outgoing and incoming halves and its probe binder.
R=lambda x,y:mk('R',num(x),num(y))
iff=lambda a,b:And(i(a,b),i(b,a))
Nb=lambda z,x,y:And(q(z,iff(R(x,z),R(y,z))),q(z,iff(R(z,x),R(z,y))))
def eqfilter(j,ls):
 tr,ts,x,y=ls;dr,j=conj(exists(j,tr));ds,j=conj(exists(j,ts));well,fil=conj(j)
 dx,j=allguard(fil,x);dy,matrix=allguard(j,y);lr,rl=conj(matrix);at,meet=imp(lr);assert imp(rl)==(meet,at);ar,n=conj(meet)
 return {'Well':well,'Filter':fil,'Matrix':matrix,'AppT':at,'AppR':ar,'Nb':n,'domains':[dr,ds,dx,dy]}
a=eqfilter(og[4],(22,23,6,7));b=eqfilter(actual,(28,29,30,31));la=eqfilter(aligned,(22,23,6,7))
fields=[('Well',6563,10037),('Filter',6783,11779),('Matrix',6779,11775),('AppT',6569,10080),('AppR',6579,10107),('Nb',6771,10442)]
for key,oid,nid in fields:assert a[key]==om[oid] and b[key]==sm[nid]
assert a['Nb']==Nb(100,6,7) and b['Nb']==Nb(4096,30,31)
assert fv(a['AppR'])=={1,17,6,7} and fv(la['AppR'])=={1,26,6,7} and fv(b['AppR'])=={1,26,30,31}
assert db(aligned)==db(actual)
NAME='actualUPSourceGamma4ToAlignedOldGamma4';sc=C['templates'][-1]
assert C['roots']==[NAME] and sc['name']==NAME and not sc['parameters'] and not sc['guards']
assert cm[sc['output']]==i(actual,aligned) and len(sc['proof'])==22858 and len(sc['disequalities'])==178
for x,y in sc['disequalities']:assert C['terms'][x][0]==C['terms'][y][0]=='NUM' and C['terms'][x][1]!=C['terms'][y][1]
assert not any(r['rule']=='CODE_ALIAS_R00'for s in C['templates']for r in s['proof'])
rp=H/'check-native-library-q218.py';RP='b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750';assert hashlib.sha256(rp.read_bytes()).hexdigest()==RP
body=[]
for st in ast.parse(rp.read_text()).body:
 if isinstance(st,ast.Assign) and isinstance(st.targets[0],ast.Tuple):break
 body.append(st)
env={'__file__':str(rp)};exec(compile(ast.Module(body=body,type_ignores=[]),str(rp),'exec'),env);replay=env['ns']['replay'];done,_,_,counts=replay(C);assert len(done)==98
negative=[]
def reject(c,label):
 assert time.monotonic()-START<25
 try:replay(c)
 except(AssertionError,KeyError,IndexError,TypeError,ValueError):negative.append(label)
 else:raise AssertionError(('corruption accepted',label))
for idx in (0,25,50,75,100,125,150,177):
 c=copy.deepcopy(C);del c['templates'][-1]['disequalities'][idx];reject(c,'missing_guard_'+str(idx))
for mode in ('forward','falsity','drop_actual_premise','shallow_C2_input','output_PT_input','fourth_not_fifth','HYP','unpaid_SUBST','self_MP','GEN_forward','GEN_row26','reverse_probe','wrong_alpha_target','parent_corruption'):
 c=copy.deepcopy(C);s=c['templates'][-1];ts=c['terms'];ix={tuple(t):j for j,t in enumerate(ts)}
 def term(*z):
  if z not in ix:ix[z]=len(ts);ts.append(list(z))
  return ix[z]
 @lru_cache(None)
 def put(j):
  t=ct[j];return term(*t)if t[0]in('NUM','VAR')else term(t[0],put(t[1]),put(t[2]))
 if mode=='forward':s['output']=put(i(aligned,actual));s['proof'][s['endpoint']]['formula']=s['output']
 elif mode=='falsity':s['output']=put(F)
 elif mode=='drop_actual_premise':s['output']=put(aligned)
 elif mode=='shallow_C2_input':s['output']=put(i(sm[11048],aligned));s['proof'][s['endpoint']]['formula']=s['output']
 elif mode=='output_PT_input':s['output']=put(i(tg[4],aligned));s['proof'][s['endpoint']]['formula']=s['output']
 elif mode=='fourth_not_fifth':s['output']=put(i(ng[3],aligned));s['proof'][s['endpoint']]['formula']=s['output']
 elif mode=='HYP':s['proof'][0]['rule']='HYP'
 elif mode=='unpaid_SUBST':s['proof'][0]['rule']='SUBST'
 elif mode=='self_MP':j,r=next((j,r)for j,r in enumerate(s['proof'])if r['rule']=='MP');r['args'][0]=j
 elif mode=='GEN_forward':next(r for r in s['proof']if r['rule']=='GEN')['args'][1]=len(s['proof'])
 elif mode=='GEN_row26':next(r for r in s['proof']if r['rule']=='GEN')['args'][0]=term('NUM',26)
 elif mode=='reverse_probe':next(r for r in s['proof']if r['rule']=='CALL'and r['args'][0]=='neighborhoodProbe4096To100')['args'][0]='neighborhoodProbe100To4096'
 elif mode=='wrong_alpha_target':next(r for r in s['proof']if r['rule']=='CALL'and r['args'][0]=='nativeAlphaLiftQuantifiedInputs')['args'][1][0]=term('NUM',26)
 else:c['templates'][0]['output']=term('NUM',1)
 reject(c,mode)
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'INDEPENDENT_U_PS_GAMMA4_REVERSE_PASS','certificate_sha256':PIN,'checker_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'reader_sha256':RP,'source_sha256':SP,'old_witness_sha256':OP,'literal_parent_templates':97,'templates':len(done),'root_rows':22858,'root_guards':178,'actual_path':[13199,12236,12230,11794],'old_path':[18676,7436,7385,6798],'zero_indexed_Gamma':4,'output_PT_excluded':[13164,13158,12722],'full_P0_substitution':[17,26],'full_P0_capture_freshenings':captures,'selected_child_equals_local_substitution':True,'free_labels':[1,26],'source_fields':fields,'negative_controls':negative,'seconds':time.monotonic()-START,'scope':'Exact reverse U-input PS Gamma4 child only, after local free17-to26 interface alignment. No outer P alpha, other reverse P0 clauses, whole P/U, X0, resource bound or kernel claim.'}
assert report['seconds']<25
out=H/'u-ps-gamma4-reverse-independent-check.json';assert not out.exists();out.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report))
