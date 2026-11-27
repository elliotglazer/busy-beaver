"""Independent exact-source and finite-native review of deep reverse Gamma1."""



from pathlib import Path



from functools import lru_cache



from collections import Counter



from datetime import datetime,timezone



import ast,copy,json,hashlib,time



H=Path(__file__).resolve().parent;seed=H/'check-gamma0-shared-app-independent.py'



assert hashlib.sha256(seed.read_bytes()).hexdigest()=='1f7f211d29bdc9971e1f078cfb54e0f85a45f2db488cda7c979299d642bc8b38'



body=[]



for st in ast.parse(seed.read_text(encoding='utf-8-sig')).body:



 if isinstance(st,ast.Assign)and any(isinstance(t,ast.Name)and t.id=='a'for t in st.targets):break



 body.append(st)



exec(compile(ast.Module(body=body,type_ignores=[]),str(seed),'exec'),globals())



QDIR=W/'lanes/q-machine/viable-alternative'

MANIFEST_PIN='f0678f79b6a1d3de53c0d49c5884d13d089337ce4855ff5dfa5cb5f244c7e31d'

manifest=load(H/'reverse-ps-p0-input-manifest.json',MANIFEST_PIN)

# Recover the genuine U antecedent P(S), keeping output P(T) distinct.



j=sm[S['roots']['X0Constant_X17']]



for z in(19,20,21):_,j=allguard(j,z)



for _ in range(5):_,j=imp(j)



_,j=conj(exists(j,22));_,j=conj(exists(j,23));_,j=conj(j);_,j=conj(j);nu,_=conj(j);assert nu==sm[13199]



sc0=next(s for s in O['templates']if s['name']=='c2Coordinates_emptySourceHasTypedUConstantMapWitnessFixed')



_,j=imp(om[sc0['output']]);_,j=conj(exists(j,22));payload,_=conj(exists(j,23));_,j=conj(payload);_,j=conj(j);_,j=conj(j);ou,_=conj(j);assert ou==om[18676]



def uparts(j,ls):



 _,j=allguard(j,ls[0]);_,j=allguard(j,ls[1]);_,j=imp(j);ps,ex=imp(j)



 _,j=conj(exists(ex,ls[2]));_,j=conj(exists(j,ls[3]));_,j=conj(j);pt,_=conj(j);return ps,pt



nps,npt=uparts(nu,(24,25,26,27));ops,opt=uparts(ou,(40,41,42,43));assert(nps,npt,ops)==(sm[12236],sm[13164],om[7436])



def pparts(j,x,y):



 _,j=allguard(j,x);_,j=allguard(j,y);_,j=imp(j);_,p0=imp(j);gs=[];j=p0



 for _ in range(10):a,j=conj(j);gs.append(a)



 gs.append(j);return p0,gs



np0,ng=pparts(nps,26,27);op0,og=pparts(ops,17,20);tp0,tg=pparts(npt,28,29)



assert np0==sm[12230]and op0==om[7385]and tp0==sm[13158]



# Reuse independently authored syntax functions, not any producer setup.



f=H/'check-u-ps-gamma4-reverse-independent.py';assert hashlib.sha256(f.read_bytes()).hexdigest()=='1678154e71487a318452155e7aa117d89ad5be90d85845a55143323a575bc095'



captures=[]



exec(compile(ast.Module(body=[n for n in ast.parse(f.read_text(encoding='utf-8-sig')).body if isinstance(n,ast.FunctionDef)and n.name in('labs','safe')],type_ignores=[]),str(f),'exec'))






UPIN='d8c9ce30ee43a83a696dc645960584a84c5e8a29a5d1c0a3e751a51d1db8c535';U=load(QDIR/'native-old-u-four-outer-linked-certificate.json',UPIN);um=canon(U['terms'])
_,outerAligned=imp(um[U['output']]);assert outerAligned==um[U['definitions']['OuterAlignedOldU']]
aps,apt=uparts(outerAligned,(24,25,26,27));assert apt==um[U['definitions']['AlignedOldPT']]==um[1214]
assert apt==safe(opt,42,26)and fv(apt)==fv(npt)=={1,26}
def details(j,x,y):
 dx,j=allguard(j,x);dy,j=allguard(j,y);well,j=imp(j);subset,p0=imp(j);return dx,dy,well,subset,p0
od=details(apt,17,20);nd=details(npt,28,29);assert od[4]==op0 and nd[4]==sm[13158]
safe.cache_clear();captures.clear();common=safe(op0,17,28);wholeCaptures=list(captures);assert wholeCaptures==[(17,28,28,101)]
def split11(j):
 out=[]
 for _ in range(10):a,j=conj(j);out.append(a)
 return out+[j]
oldClauses=split11(common);newClauses=split11(nd[4]);sourceIds=[next(k for k,v in enumerate(sm)if v==a)for a in newClauses]
assert sourceIds==[12452,12484,12655,12695,12722,12756,12822,12862,12966,13072,13128]
clauseEvents=[]
for k in range(11):
 safe.cache_clear();captures.clear();a=safe(og[k],17,28);assert a==oldClauses[k]and fv(a)==fv(newClauses[k])=={1,28}and db(a)==db(newClauses[k]);clauseEvents.append(list(captures))
assert clauseEvents[5]==[(17,28,28,101)]and all(not v for k,v in enumerate(clauseEvents)if k!=5)
assert ct[oldClauses[5]][0]=='Q'and ct[ct[oldClauses[5]][1]]==('NUM',101)
assert ct[oldClauses[10]][0]=='Q'and ct[ct[oldClauses[10]][1]]==('NUM',24)
# Proposed principal P alignment: its paid native proof is NOT assumed.
t=ct[apt];assert t[0]=='Q'and ct[t[1]]==('NUM',17)
b=safe(t[2],17,28);d,bq=imp(b);t=ct[bq];assert t[0]=='Q'and ct[t[1]]==('NUM',20)
aligned=q(28,i(d,q(29,safe(t[2],20,29))));ad=details(aligned,28,29)
assert ad[4]==common and fv(aligned)=={1,26}and db(apt)==db(aligned)==db(npt)
R=lambda x,y:mk('R',num(x),num(y));Dold=lambda x:q(2,i(R(1,2),R(x,2)));Dnew=lambda x:q(x+1,i(R(1,x+1),R(x,x+1)))
assert ad[0]==Dold(28)and ad[1]==Dold(29)and nd[0]==Dnew(28)and nd[1]==Dnew(29)
assert [next(k for k,v in enumerate(sm)if v==a)for a in nd]==[594,723,10037,12423,13158]
# Record exact main quantifier roles up to the first matrix. Pair-code binders
# remain in complete formulas; this short role list does not define the proof.
def roles(j,limit):
 out=[]
 for _ in range(limit):
  t=ct[j]
  if t[0]=='Q':z=ct[t[1]][1];out.append(['All',z]);_,j=allguard(j,z)
  elif t[0]=='I'and t[2]==F and ct[t[1]][0]=='Q':z=ct[ct[t[1]][1]][1];out.append(['Ex',z]);_,j=conj(exists(j,z))
  elif t[0]=='I'and t[2]==F:_,j=conj(j);out.append(['And'])
  else:_,j=imp(j);out.append(['Imp'])
 return out
limits=[8,8,11,11,5,7,8,8,11,11,11]
roleRows=[{'index':k,'old':roles(oldClauses[k],limits[k]),'actual':roles(newClauses[k],limits[k])}for k in range(11)]
# Replay the already-paid outer-U source and exact five-row join.
rp=H/'check-native-library-q218.py';RP='b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750';assert hashlib.sha256(rp.read_bytes()).hexdigest()==RP
rb=[]
for st in ast.parse(rp.read_text()).body:
 if isinstance(st,ast.Assign)and isinstance(st.targets[0],ast.Tuple):break
 rb.append(st)
env={'__file__':str(rp)};exec(compile(ast.Module(body=rb,type_ignores=[]),str(rp),'exec'),env);replay=env['ns']['replay']
paths={'s':QDIR/'native-old-u-s-outer-alpha-certificate.json','t':QDIR/'native-old-u-t-outer-alpha-certificate.json','adapter':K/'native-neighborhood-probe-change-certificate.json'}
pcs={};vfs={}
for name,path in paths.items():
 c=load(path,U['parent_pins'][name]);pcs[name]=c;vfs[name],_,_,_=replay(c)
def native(alias,name,args):
 c=pcs[alias];sc=vfs[alias][name];assert not sc['guards']and len(args)==len(sc['parameters']);sub=dict(zip(sc['parameters'],args))
 @lru_cache(None)
 def val(j):
  if j in sub:return sub[j]
  t=c['terms'][j]
  if t[0]=='NUM':return mk(*t)
  assert t[0]in('I','Q','R','E');return mk(t[0],val(t[1]),val(t[2]))
 for a,b in sc['disequalities']:
  x,y=ct[val(a)],ct[val(b)];assert x[0]==y[0]=='NUM'and x[1]!=y[1]
 return val(sc['output'])
def checkU(c):
 m=canon(c['terms']);out=[];assert c['parent_pins']==U['parent_pins']
 for k,r in enumerate(c['proof']):
  if r['rule']=='CALL':a=native(r['parent'],r['export'],[m[z]for z in r['args']])
  else:
   assert r['rule']=='MP';p,q=r['args'];assert 0<=p<k and 0<=q<k;x,a=imp(out[p]);assert x==out[q]
  assert a==m[r['formula']];out.append(a)
 assert len(out)==5 and c['endpoint']==4 and out[-1]==m[c['output']]==i(ou,outerAligned)
checkU(U)
# Exact reusable Gamma4 interfaces; no entire Gamma4 proof is present here.
g4=oldClauses[4];ng4=newClauses[4]
_,j=conj(exists(g4,22));_,j=conj(exists(j,23));ow4,of4=conj(j)
_,j=conj(exists(ng4,30));_,j=conj(exists(j,31));nw4,nf4=conj(j)
assert nw4==sm[10861]
# Identify local member-aligned formulas syntactically; the missing alpha
# step must prove this identification inside the native calculus later.
@lru_cache(None)
def rename4(j):
 t=ct[j]
 if t[0]in('NUM','R'):return j
 if t[0]=='I':return i(rename4(t[1]),rename4(t[2]))
 z=ct[t[1]][1];dest={22:30,23:31}.get(z,z);b=safe(t[2],z,dest)if dest!=z else t[2];return q(dest,rename4(b))
g4outer=rename4(g4);_,j=conj(exists(g4outer,30));_,j=conj(exists(j,31));ow4aligned,of4aligned=conj(j)
_,body=allguard(of4aligned,6);_,matrix=allguard(body,7);memberMatrix=safe(safe(matrix,6,32),7,33);memberFilter=q(32,i(Dold(32),q(33,i(Dold(33),memberMatrix))))
assert db(memberFilter)==db(nf4)
well=load(E/'native-c2-gamma2-output-well-certificate.json','6791463a9b0e6bf4d8bfa9c9b595ef95931ba7808e4ce8c978c443aea1fee6c7');wm=canon(well['terms']);wellroot=next(x for x in well['templates']if x['name']=='oldWell30Support31ToActual10861');assert wm[wellroot['output']]==i(ow4aligned,nw4)
# Existing whole-clause endpoints at tested24 or26 do not equal tested28.
for k,item in enumerate(manifest['clauses']):
 c=load(W/item['path'],item['sha256']);m=canon(c['terms']);out=m[c['output']]if item['native_export']is None else m[next(z for z in c['templates']if z['name']==item['native_export'])['output']]
 assert out!=i(oldClauses[k],newClauses[k])
# Serialize complete source formulas and proposed, explicitly unproved goals.
terms=[];index={}
@lru_cache(None)
def put(j):
 t=ct[j];z=tuple(t)if t[0]=='NUM'else(t[0],put(t[1]),put(t[2]))
 if z not in index:assert len(terms)<50000;index[z]=len(terms);terms.append(list(z))
 return index[z]
oldIds=[6617,6649,6716,6756,6798,6875,6941,7015,7161,7244,7355]
clauses=[{'index':k,'raw_old_source_id':oldIds[k],'actual_source_id':sourceIds[k],'old_common_conjunct':put(oldClauses[k]),'actual_conjunct':put(newClauses[k]),'goal':put(i(oldClauses[k],newClauses[k])),'capture_events':clauseEvents[k]}for k in range(11)]
guards=[{'name':name,'direction':'actual_to_old','actual':put(a),'old':put(b),'goal':put(i(a,b))}for name,a,b in zip(('tested_D','support_D','Well','Subset'),nd[:4],ad[:4])]
roots={'old_PT_from_paid_U':put(apt),'actual_PT':put(npt),'proposed_outer_aligned_old_PT_UNPROVED':put(aligned),'whole_P_goal_UNPROVED':put(i(apt,npt)),'old_common_P0':put(common),'actual_P0':put(nd[4]),'P0_goal_UNPROVED':put(i(common,nd[4])),'Gamma4_proposed_outer_aligned_UNPROVED':put(g4outer),'Gamma4_proposed_members_filter_UNPROVED':put(memberFilter)}
payload={'format':'forward-output-pt-exact-intake-v1','terms':terms,'source_pins':{'full_x0':SP,'whole_old_witness':OP,'paid_outer_U':UPIN},'roots':roots,'guards':guards,'clauses':clauses,'role_rows':roleRows,'source_P_PT_P0':[13199,13164,13158],'old_U_PT':[18676,7457],'paid_outer_U_PT_id':1214,'whole_capture_events':wholeCaptures,'status':'EXACT_SOURCE_INTAKE_ONLY_NO_NEW_CLAUSE_PROOF','meaning':'Forward old output P(T26) to actual P(T26), tested relation28/support29. Native proof of principal P alpha, guard conversions and all eleven P0 children remains to be supplied; retained source shapes are not inference rules.'}
# Refute common intake substitutions, source scope confusion and lost capture.
negative=[]
def chk(c):
 assert c['source_pins']==payload['source_pins']and c['source_P_PT_P0']==[13199,13164,13158]and c['old_U_PT']==[18676,7457]
 assert c['terms']==terms and c['roots']==roots and c['guards']==guards and c['clauses']==clauses and c['role_rows']==roleRows and c['whole_capture_events']==[(17,28,28,101)]
for mode in('PS_for_PT','shallow_for_PT','wrong_common_capture','Gamma10_for_Gamma5_capture','reverse_guard','old_clause_reused','no_whole_P_alpha','wrong_subset_direction'):
 c=copy.deepcopy(payload)
 if mode=='PS_for_PT':c['source_P_PT_P0']=[13199,12236,12230]
 elif mode=='shallow_for_PT':c['source_P_PT_P0']=[13199,11490,11484]
 elif mode=='wrong_common_capture':c['whole_capture_events']=[(17,26,26,101)]
 elif mode=='Gamma10_for_Gamma5_capture':c['clauses'][10]['capture_events']=c['clauses'][5]['capture_events'];c['clauses'][5]['capture_events']=[]
 elif mode=='reverse_guard':c['guards'][0]['direction']='old_to_actual'
 elif mode=='old_clause_reused':c['clauses'][4]['goal']=c['clauses'][3]['goal']
 elif mode=='no_whole_P_alpha':c['roots']['proposed_outer_aligned_old_PT_UNPROVED']=roots['old_PT_from_paid_U']
 else:c['guards'][3]['actual'],c['guards'][3]['old']=c['guards'][3]['old'],c['guards'][3]['actual']
 try:chk(c)
 except AssertionError:negative.append(mode)
 else:raise AssertionError(('mutation accepted',mode))
chk(payload);raw=(json.dumps(payload,separators=(',',':'))+'\n').encode();assert len(raw)<3*1048576 and time.monotonic()-START<25
p=H/'forward-output-pt-exact-intake.json';assert not p.exists();p.write_bytes(raw)
report={'utc':datetime.now(timezone.utc).isoformat(),'status':payload['status'],'intake_sha256':hashlib.sha256(raw).hexdigest(),'bytes':len(raw),'terms':len(terms),'generator_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'actual_source_ids':sourceIds,'whole_capture_events':wholeCaptures,'paid_outer_U_replayed_native_templates':{a:len(v)for a,v in vfs.items()},'paid_outer_U_link_rows':5,'negative_controls':negative,'seconds':time.monotonic()-START,'no_new_clause_proof':True}
p=H/'forward-output-pt-exact-intake-check.json';assert not p.exists();p.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report))
