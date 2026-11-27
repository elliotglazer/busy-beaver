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

QDIR=W/'lanes/q-machine/viable-alternative';LP='134919c00c850627ba8e9a65f5aa9aabac8a73467e2884c4b821b1899665d1fc'
L=load(QDIR/'native-u-output-pt-gamma0-forward-linked-certificate.json',LP)
SPECS={
'outer':(QDIR/'native-u-output-pt-gamma0-outer-certificate.json','1ff467f28c4b0169c39b88e149642891401a3cdb7560c3ce36d88276d000440b'),
'well_output':(QDIR/'native-u-output-pt-gamma0-well-certificate.json','bf918273fd4d117c013efc1febcbe45afb4e4e30b6dfcdf2422bc48e1000ab1f'),
'well_param':(H/'native-u-ps-gamma6-well-certificate.json','5c4bbd2a8e7c55b26c1b4c21d6785bb4198c18f90d98c1014395bc94e76e586b'),
'app':(H/'native-u-ps-gamma8-app-certificate.json','bc99caf62ab30c9f0c0f45ed7eed14cc7600c3c1019342adf88f3d261cc7cb6d'),
'domains':(QDIR/'native-domain-probe-schema-certificate.json','c4fbb57fa9b71ffa67c8c3b942244719b98b399e94402b8232c924db84950089'),
'ops':(E/'native-gamma0-congruence-operations-certificate.json','6c1a1f09e6352562dd4fe34e6fc47e26871080eda845e45d440a05826a753f8a')}
certs={a:load(*v)for a,v in SPECS.items()};maps={a:canon(c['terms'])for a,c in certs.items()};lm=canon(L['terms'])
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

a=H/'check-gamma9-complete-linked-independent.py';assert hashlib.sha256(a.read_bytes()).hexdigest()=='fc920d0e5fb39c5bd2d5c3f16489ca95813e8db43d27dc03e07211d739382198'

exec(compile(ast.Module(body=[n for n in ast.parse(a.read_text(encoding='utf-8-sig')).body if isinstance(n,ast.FunctionDef)and n.name in('parts8','renamed','rowform','putter')],type_ignores=[]),str(a),'exec'))

R=lambda x,y:mk('R',num(x),num(y));iff=lambda a,b:And(i(a,b),i(b,a));Nb=lambda z,x,y:And(q(z,iff(R(x,z),R(y,z))),q(z,iff(R(z,x),R(z,y))))

oldD=lambda x:q(2,i(R(1,2),R(x,2)));actualD=lambda x:q(x+1,i(R(1,x+1),R(x,x+1)))

UPIN='d8c9ce30ee43a83a696dc645960584a84c5e8a29a5d1c0a3e751a51d1db8c535';IPIN='0a11951069c2408f37152265e335a2f85fd4272d8bb928bac1f4943c5f1436af'
U=load(QDIR/'native-old-u-four-outer-linked-certificate.json',UPIN);um=canon(U['terms']);_,outerU=imp(um[U['output']]);_,apt=uparts(outerU,(24,25,26,27))
assert apt==um[1214]==um[U['definitions']['AlignedOldPT']]==safe(opt,42,26)
apt0,aptg=pparts(apt,17,20);assert apt0==op0 and tp0==sm[13158]
safe.cache_clear();captures.clear();full=safe(apt0,17,28);wholeEvents=list(captures);assert wholeEvents==[(17,28,28,101)]
old=conj(full)[0];newg=tg[0];oldg=aptg[0];assert oldg==om[6617]and newg==sm[12452]and old==safe(oldg,17,28)and fv(old)==fv(newg)=={1,28}
safe.cache_clear();captures.clear();assert safe(oldg,17,28)==old and not captures
oparts=filterparts(oldg,[12,21,22,23,6,7]);nparts=filterparts(newg,[30,31,32,33,34,35])
for key,src in(('WellA',6540),('WellT',6563),('Filter',6597),('Matrix',6593),('AppT',6569),('AppR',6579),('AppA',6585)):assert oparts[key]==om[src]
assert nparts['WellA']==sm[10861]and nparts['WellT']==sm[11618]
ren={12:30,21:31,22:32,23:33};outerAligned,changes=renamed(old,ren);assert changes==Counter({x:1 for x in ren})
op=filterparts(outerAligned,[30,31,32,33,6,7]);oldFilter=op['Filter'];newFilter,changes2=renamed(oldFilter,{6:34,7:35});assert changes2==Counter({6:1,7:1})
@lru_cache(None)
def replaceFilter(j):
 if j==oldFilter:return newFilter
 t=ct[j]
 if t[0]in('NUM','R'):return j
 if t[0]=='I':return i(replaceFilter(t[1]),replaceFilter(t[2]))
 assert t[0]=='Q';return mk('Q',t[1],replaceFilter(t[2]))
middle=replaceFilter(outerAligned);mparts=filterparts(middle,[30,31,32,33,34,35])
assert mparts['WellA']==op['WellA']and mparts['WellT']==op['WellT']and mparts['Filter']==newFilter
assert {6,7}<=bound(mparts['WellA'])and {6,7}<=bound(mparts['WellT'])
assert fv(middle)=={1,28}and db(old)==db(middle)==db(newg)
expecteddefs={'OriginalOutputPTGamma0At28':old,'OuterMemberAlignedOldOutputGamma0':middle,'ActualOutputPTGamma0_12452':newg}
assert{k:lm[v]for k,v in L['definitions'].items()}==expecteddefs
for alias,defs,left,right,nrows,nguards in(
 ('outer',{'OriginalOutputPTGamma0At28':old,'OuterMemberAlignedOldOutputGamma0':middle},old,middle,11266,147),
 ('well_output',{'OldWell32Support33':mparts['WellT'],'ActualWell11618':nparts['WellT']},mparts['WellT'],nparts['WellT'],8722,110)):
 c=certs[alias];m=maps[alias];sc=c['templates'][-1]
 assert c['templates'][:97]==P['templates']and c['terms'][:len(P['terms'])]==P['terms']and c['parent_certificate_sha256']==PP
 assert{k:m[v]for k,v in c['definitions'].items()}==defs
 assert len(c['templates'])==98 and not sc['parameters']and not sc['guards']and m[sc['output']]==i(left,right)and len(sc['proof'])==nrows and len(sc['disequalities'])==nguards
 assert c['whole_witness_sha256']==OP and c['full_x0_sha256']==SP and c['PT_intake_sha256']==IPIN and c['paid_outer_U_sha256']==UPIN
 assert c['actual_PT_P0_Gamma0']==[13164,13158,12452]and c['old_P0_Gamma0']==[7385,6617]and c['paid_old_PT']==1214 and c['whole_substitution']==[17,28]
 for a,b in sc['disequalities']:assert c['terms'][a][0]==c['terms'][b][0]=='NUM'and c['terms'][a][1]!=c['terms'][b][1]
 assert db(left)==db(right)
probeCalls=Counter(r['args'][0]for r in certs['well_output']['templates'][-1]['proof']if r['rule']=='CALL'and r['args'][0]in('neighborhoodProbe100To4096','neighborhoodProbe4096To100'))
assert probeCalls['neighborhoodProbe100To4096']and probeCalls['neighborhoodProbe4096To100']
# Every finite parent is replayed; existing independently accepted shared interfaces are consumed exactly.

rp=H/'check-native-library-q218.py';RP='b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750';assert hashlib.sha256(rp.read_bytes()).hexdigest()==RP

body=[]

for st in ast.parse(rp.read_text()).body:

 if isinstance(st,ast.Assign)and isinstance(st.targets[0],ast.Tuple):break

 body.append(st)

env={'__file__':str(rp)};exec(compile(ast.Module(body=body,type_ignores=[]),str(rp),'exec'),env);replay=env['ns']['replay'];verified={}

for alias,c in certs.items():

 assert time.monotonic()-START<25 and not any(r['rule']=='CODE_ALIAS_R00'for s in c['templates']for r in s['proof'])

 verified[alias],_,_,_=replay(c)

extra={'composition','distribution','neighborhoodProbe100To4096','neighborhoodProbe4096To100'}

def native(alias,name,args):

 c=certs[alias];assert name in set(c['roots'])|(extra if alias=='ops'else set());sc=verified[alias][name];assert len(args)==len(sc['parameters'])and not sc['guards'];sub=dict(zip(sc['parameters'],args))

 @lru_cache(None)

 def val(j):

  if j in sub:return sub[j]

  t=c['terms'][j]

  if t[0]=='NUM':return mk(*t)

  assert t[0]in('I','Q','R','E');return mk(t[0],val(t[1]),val(t[2]))

 for x,y in sc['disequalities']:

  a,b=ct[val(x)],ct[val(y)];assert a[0]==b[0]=='NUM'and a[1]!=b[1]

 return val(sc['output'])

def check(packet):
 assert packet['parent_pins']=={a:v[1]for a,v in SPECS.items()}
 assert packet['source_pins']=={'full_x0':SP,'whole_witness':OP,'paid_outer_U':UPIN,'PT_intake':IPIN}
 assert packet['actual_PT_P0_Gamma0']==[13164,13158,12452]and packet['old_P0_Gamma0']==[7385,6617]and packet['paid_old_PT']==1214 and packet['whole_substitution']==[17,28]
 pm=canon(packet['terms']);assert{k:pm[v]for k,v in packet['definitions'].items()}==expecteddefs;out=[];gens=[]
 for j,r in enumerate(packet['proof']):
  rule=r['rule'];args=r['args']
  if rule=='CALL':f=native(r['parent'],r['export'],[pm[a]for a in args])
  elif rule=='MP':
   assert len(args)==2 and all(type(k)is int and 0<=k<j for k in args);a,b=imp(out[args[0]]);assert a==out[args[1]];f=b
  else:
   assert rule=='GEN'and len(args)==2;z,k=args;assert type(k)is int and 0<=k<j and ct[pm[z]][0]=='NUM';f=mk('Q',pm[z],out[k]);gens.append(ct[pm[z]][1])
  assert f==pm[r['formula']];out.append(f)
 assert packet['endpoint']==len(out)-1 and out[-1]==pm[packet['output']]==i(old,newg)and len(out)==124 and set(gens)==set(range(30,36))
 return out
rows=check(L)
assert native('well_param','actual10861ToOldWell30Support31',[])==i(nparts['WellA'],mparts['WellA'])
assert native('well_output','oldWell32Support33ToActual11618',[])==i(mparts['WellT'],nparts['WellT'])
appcalls=Counter()
for r in L['proof']:
 if r['rule']=='CALL'and r['parent']=='app':v=L['terms'][r['args'][0]];assert v[0]=='NUM';appcalls[r['export'],v[1]]+=1
names=certs['app']['roots'];assert len(names)==2
for value,key in((28,'AppR'),(30,'AppA'),(32,'AppT')):
 assert native('app',names[0],[num(value)])==i(mparts[key],nparts[key])
 assert native('app',names[1],[num(value)])==i(nparts[key],mparts[key])
assert appcalls==Counter({(name,value):1 for name in names for value in(28,30,32)})
negative=[]
def reject(c,label,fn):
 assert time.monotonic()-START<25
 try:fn(c)
 except(AssertionError,KeyError,IndexError,TypeError,ValueError):negative.append(label)
 else:raise AssertionError(('corruption accepted',label))
for alias in('outer','well_output'):
 for mode in('missing_first_guard','missing_middle_guard','missing_last_guard','HYP','selfMP','GEN_forward','reverse_endpoint'):
  c=copy.deepcopy(certs[alias]);sc=c['templates'][-1];term,put,ix=putter(c['terms'])
  if mode.startswith('missing_'):n=len(sc['disequalities']);del sc['disequalities'][{'missing_first_guard':0,'missing_middle_guard':n//2,'missing_last_guard':n-1}[mode]]
  elif mode=='HYP':sc['proof'][0]['rule']='HYP'
  elif mode=='selfMP':j,r=next((j,r)for j,r in enumerate(sc['proof'])if r['rule']=='MP');r['args'][0]=j
  elif mode=='GEN_forward':next(r for r in sc['proof']if r['rule']=='GEN')['args'][1]=len(sc['proof'])
  else:a,b=imp(maps[alias][sc['output']]);sc['output']=put(i(b,a));sc['proof'][sc['endpoint']]['formula']=sc['output']
  reject(c,alias+'_'+mode,replay)
for mode in('wrong_pin','wrong_paid_PT','PS_scope','shallow_scope','wrong_substitution','reverse','HYP','SUBST','selfMP','GEN_forward','wrongGEN','reverse_parameter_Well','reverse_output_Well','wrong_App_row','forbidden_App5','forbidden_App36','wrong_Alpha','unpaid_members','negative_filter','wrong_final_premise'):
 c=copy.deepcopy(L);term,put,ix=putter(c['terms'])
 if mode=='wrong_pin':c['parent_pins']['app']='0'*64
 elif mode=='wrong_paid_PT':c['paid_old_PT']=1163
 elif mode=='PS_scope':c['actual_PT_P0_Gamma0']=[12236,12230,11524]
 elif mode=='shallow_scope':c['actual_PT_P0_Gamma0']=[11490,11484,10767]
 elif mode=='wrong_substitution':c['whole_substitution']=[17,26]
 elif mode=='reverse':c['output']=put(i(newg,old));c['proof'][-1]['formula']=c['output']
 elif mode in('HYP','SUBST'):c['proof'][0]['rule']=mode
 elif mode=='selfMP':j,r=next((j,r)for j,r in enumerate(c['proof'])if r['rule']=='MP');r['args'][0]=j
 elif mode=='GEN_forward':next(r for r in c['proof']if r['rule']=='GEN')['args'][1]=len(c['proof'])
 elif mode=='wrongGEN':next(r for r in c['proof']if r['rule']=='GEN')['args'][0]=term('NUM',28)
 elif mode=='reverse_parameter_Well':r=next(r for r in c['proof']if r.get('parent')=='well_param');r['parent']='well_output';r['export']='oldWell32Support33ToActual11618'
 elif mode=='reverse_output_Well':r=next(r for r in c['proof']if r.get('parent')=='well_output');r['parent']='well_param';r['export']='actual10861ToOldWell30Support31'
 elif mode in('wrong_App_row','forbidden_App5','forbidden_App36'):next(r for r in c['proof']if r.get('parent')=='app')['args'][0]=term('NUM',{'wrong_App_row':30,'forbidden_App5':5,'forbidden_App36':36}[mode])
 elif mode=='wrong_Alpha':next(r for r in c['proof']if r.get('parent')=='outer')['export']='unprovedAlpha'
 elif mode=='unpaid_members':c['definitions']['OuterMemberAlignedOldOutputGamma0']=put(outerAligned)
 elif mode=='negative_filter':c['output']=put(i(old,sm[12484]));c['proof'][-1]['formula']=c['output']
 else:c['proof'][-1]['args'][1]=0
 reject(c,'link_'+mode,check)
fields={k:{'old':next(j for j,v in enumerate(om)if v==oparts[k]),'actual':next(j for j,v in enumerate(sm)if v==nparts[k])}for k in oparts}
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'INDEPENDENT_FORWARD_OUTPUT_PT_GAMMA0_PASS','certificate_sha256':LP,'checker_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'reader_sha256':RP,'source_pins':L['source_pins'],'parent_pins':L['parent_pins'],'actual_PT_P0_Gamma0':[13164,13158,12452],'paid_old_PT':1214,'old_P0_Gamma0':[7385,6617],'whole_substitution':[17,28],'whole_capture_events':wholeEvents,'Gamma0_initial_capture_events':[],'exact_fields':fields,'outer_binder_map':ren,'member_map':{6:34,7:35},'new_parent_rows_guards':{'outer':[11266,147],'well_output':[8722,110]},'Well_probe_calls':dict(probeCalls),'replayed_parent_templates':{a:len(v)for a,v in verified.items()},'link_rows':len(rows),'App_calls':[list(k)+[v]for k,v in appcalls.items()],'negative_controls':negative,'seconds':time.monotonic()-START,'scope':'Independent source/native acceptance of forward output-PT Gamma0 only, including two new finite parents. Shared App and reverse parameter Well are replayed and have prior distinct source reviews; no self-certification of those authored dependencies. No whole PT/P0/U or kernel claim.'}
assert report['seconds']<25
p=H/'forward-output-pt-gamma0-independent-check.json';assert not p.exists();p.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report))
