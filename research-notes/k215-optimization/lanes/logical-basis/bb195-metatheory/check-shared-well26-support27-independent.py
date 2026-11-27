"""Independent exact Well26/support27 conversion at Gamma0 and U occurrences."""
from pathlib import Path
import ast,copy,hashlib,json,time
H=Path(__file__).resolve().parent;seed=H/'check-gamma0-shared-app-independent.py';assert hashlib.sha256(seed.read_bytes()).hexdigest()=='1f7f211d29bdc9971e1f078cfb54e0f85a45f2db488cda7c979299d642bc8b38'
body=[]
for st in ast.parse(seed.read_text(encoding='utf-8-sig')).body:
 if isinstance(st,ast.Assign)and any(isinstance(t,ast.Name)and t.id=='a'for t in st.targets):break
 body.append(st)
exec(compile(ast.Module(body=body,type_ignores=[]),str(seed),'exec'),globals())
CP='1bc77186dd6c655491d1b33eb90f9d4b963809fbbcfef419d21a8a2117f60597';C=load(E/'native-c2-shared-well26support27-v2-certificate.json',CP);cm=canon(C['terms'])
assert len(C['templates'])==99 and C['templates'][:97]==P['templates']and C['terms'][:len(P['terms'])]==P['terms']and C['source_pin']==P['source_pin']
oldfile=E/'native-c2-shared-well26support27-certificate.json';oldraw=oldfile.read_bytes();draft=json.loads(oldraw);draftpin=hashlib.sha256(oldraw).hexdigest();assert draft['authoring_caps']['proof_dag_nodes']==25000
draft['authoring_caps']['proof_dag_nodes']=50000;assert draft==C
assert oparts['WellA']==om[6540]and nparts['WellA']==sm[9850]
a=substitute_free(substitute_free(oparts['WellA'],12,26),21,27);b=nparts['WellA'];assert fv(a)==fv(b)=={1,26,27}and db(a)==db(b)
# Recover the second occurrence from the actual enclosing C2 output, not U metadata.
j=sm[S['roots']['X0Constant_X17']]
for z in(19,20,21):_,j=allguard(j,z)
for _ in range(5):_,j=imp(j)
_,j=conj(exists(j,22));_,j=conj(exists(j,23));_,j=conj(j);_,j=conj(j);u,_=conj(j);assert u==sm[13199]
_,j=allguard(u,24);_,j=allguard(j,25);_,j=imp(j);_,j=imp(j);_,j=conj(exists(j,26));_,j=conj(exists(j,27));uwell,_=conj(j);assert uwell==b
assert {k:cm[v]for k,v in C['definitions'].items()}=={'OldWell26Support27':a,'ActualWell9850':b}
# Inspect the complete supported-relation Well shape and its D guards.
R=lambda x,y:mk('R',num(x),num(y))
def well_parts(j,labels):
 ps,x,y=labels;ds=[]
 for z in labels:d,j=allguard(j,z);ds.append(d)
 antecedent,result=imp(j);member,pair=conj(antecedent);supportx,supporty=conj(result)
 assert member==R(26,ps)and(supportx,supporty)==(R(27,x),R(27,y))
 assert fv(pair)=={1,ps,x,y}
 for z,d in zip(labels,ds):assert fv(d)=={1,z}
 return {'domains':ds,'matrix':j,'antecedent':antecedent,'member':member,'pair':pair,'result':result,'supportx':supportx,'supporty':supporty}
ow=well_parts(a,[5,6,7]);nw=well_parts(b,[28,29,30])
# Pair is fully retained under the implication; no endpoint guard moved into App.
assert {100}<=bound(ow['pair'])and{4096}<=bound(nw['pair'])
ROOTS=['oldWell26Support27ToActual9850','actual9850ToOldWell26Support27'];assert C['roots']==ROOTS
for sc,left,right,rows in zip(C['templates'][-2:],[a,b],[b,a],[8750,8744]):
 assert sc['name']in ROOTS and not sc['parameters']and not sc['guards']and cm[sc['output']]==i(left,right)and len(sc['proof'])==rows and len(sc['disequalities'])==109
 for x,y in sc['disequalities']:assert C['terms'][x][0]==C['terms'][y][0]=='NUM'and C['terms'][x][1]!=C['terms'][y][1]
 assert all(z['rule']in('CALL','MP','GEN','SYM','H1')for z in sc['proof'])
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
 for k in(0,18,36,54,72,90,108):
  bad=copy.deepcopy(C);del bad['templates'][off]['disequalities'][k];reject(bad,str(off)+'_missing_guard_'+str(k))
 for mode in('reverse_endpoint','wrong_GEN','self_MP','invented_ALPHA','reverse_probe','drop_Dy','wrong_support_row'):
  bad=copy.deepcopy(C);sc=bad['templates'][off];ts=bad['terms'];ix={tuple(t):j for j,t in enumerate(ts)}
  def term(*z):
   if z not in ix:ix[z]=len(ts);ts.append(list(z))
   return ix[z]
  @lru_cache(None)
  def put(j):
   t=ct[j];return term(*t)if t[0]in('NUM','VAR')else term(t[0],put(t[1]),put(t[2]))
  if mode=='reverse_endpoint':sc['output']=C['templates'][-1 if off==-2 else -2]['output']
  elif mode=='wrong_GEN':next(z for z in sc['proof']if z['rule']=='GEN')['args'][0]=term('NUM',26)
  elif mode=='self_MP':
   j,z=next((j,z)for j,z in enumerate(sc['proof'])if z['rule']=='MP');z['args'][0]=j
  elif mode=='invented_ALPHA':sc['proof'][0]['rule']='ALPHA'
  elif mode=='reverse_probe':
   z=next(z for z in sc['proof']if z['rule']=='CALL'and z['args'][0]in('neighborhoodProbe100To4096','neighborhoodProbe4096To100'));z['args'][0]='neighborhoodProbe4096To100'if z['args'][0]=='neighborhoodProbe100To4096'else'neighborhoodProbe100To4096'
  else:
   if mode=='drop_Dy':wrong=q(28,i(nw['domains'][0],q(29,i(nw['domains'][1],q(30,nw['matrix'])))))
   else:wrong=q(28,i(nw['domains'][0],q(29,i(nw['domains'][1],q(30,i(nw['domains'][2],i(nw['antecedent'],And(R(26,29),R(26,30)))))))))
   assert wrong!=b;sc['output']=term('I',put(a),put(wrong))if off==-2 else term('I',put(wrong),put(a));sc['proof'][sc['endpoint']]['formula']=sc['output']
  reject(bad,str(off)+'_'+mode)
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'INDEPENDENT_SHARED_WELL26_SUPPORT27_PASS','certificate_sha256':CP,'checker_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'reader_sha256':RP,'source_sha256':SP,'whole_witness_sha256':OP,'retained_draft_sha256':draftpin,'draft_only_change':'authoring_caps.proof_dag_nodes25000to50000','templates':len(done),'literal_parent_templates':97,'old_Well':6540,'actual_Well':9850,'actual_occurrences':['Gamma0_10767_parameter_guard','U13199_output_Ex26_Ex27'],'free_role_alignment':[[12,26],[21,27]],'Well_universal_binders':{'old':[5,6,7],'actual':[28,29,30]},'free_labels':[1,26,27],'root_rows':[8750,8744],'root_guards':109,'negative_controls':negative,'seconds':time.monotonic()-START,'scope':'Both exact local Well26/support27 implications; no outer Gamma0/U typing assembly or full closure.'}
assert report['seconds']<25
out=H/'shared-well26-support27-independent-check.json';assert not out.exists();out.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report))
