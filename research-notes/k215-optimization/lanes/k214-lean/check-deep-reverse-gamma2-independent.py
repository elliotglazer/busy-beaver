"""Independent exact deep reverse Gamma2 source and native-proof audit."""
from pathlib import Path
from functools import lru_cache
from datetime import datetime,timezone
import ast,copy,hashlib,json,time
OWN=Path(__file__).resolve().parent;CHECKER=Path(__file__).resolve();START=time.monotonic();W=OWN.parents[1]
H=W/'lanes/q-machine/viable-alternative';M=W/'lanes/logical-basis/bb195-metatheory';K=W/'lanes/k-schema/viable-alternative';E=W/'lanes/equality-seed/full-q-n-calculus'
ref=H/'review_deep_reverse_u_ps_gamma6.py';REFPIN='a212f02a56157c6338507b8ab4b45a6ac8acde7a410e2c8d4872893b8f882b10';assert hashlib.sha256(ref.read_bytes()).hexdigest()==REFPIN
# Reuse only independently written parsing/syntax functions. No old proof is run.
names={'load','mk','import_','im','both','ex','ad','fv','rename_free','nthconj','labs','safe','Nb','Sing','Double','Pair','App','Well','hd','ha','he','hs','hb','hp','happ','hw'}
syntax=[n for n in ast.parse(ref.read_text()).body if isinstance(n,ast.FunctionDef)and n.name in names]
assert {n.name for n in syntax}==names
exec(compile(ast.Module(body=syntax,type_ignores=[]),str(ref)+'[syntax only]','exec'))
ts=[];ix={};N=lambda n:mk('NUM',n);F=N(1);I=lambda a,b:mk('I',a,b);Q=lambda x,a:mk('Q',N(x),a);R=lambda x,y:mk('R',N(x),N(y));Not=lambda a:I(a,F);And=lambda a,b:Not(I(a,Not(b)));Iff=lambda a,b:And(I(a,b),I(b,a));Ex=lambda x,a:Not(Q(x,Not(a)));Or=lambda a,b:I(Not(a),b)
D=lambda x:Q(2,I(R(1,2),R(x,2)));All=lambda x,a:Q(x,I(D(x),a));ExD=lambda x,a:Ex(x,And(D(x),a))
LP='1de64e79d3f7598bd4f2e856996d671f7aad609c6c671c2292de2461c9d56a03';XP='07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f';WP='ca1fa0f1cd297eeab4814eeeb9a2a0543fc9a48359e423737a4147c50411cbad';BP='65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c'
NOTE='dbc3ea7f50cc5c59d2da479932af1ffb3e47e65c890cdf21900870981ca4a46d';assert hashlib.sha256((H/'native-u-ps-gamma2-reverse-linked-proof.txt').read_bytes()).hexdigest()==NOTE
spec={
 'outer':(H/'native-u-ps-gamma2-outer-certificate.json','39ace34511d8035d85506122cb82a79de5f8f343d1ecf75e67076e66fbeceaf0'),
 'well_output':(M/'native-u-ps-gamma8-well-certificate.json','15f9220440bb25a63bab2848a8e8759202ece59d9c9248b55f3e447ab8ab2788'),
 'well_param':(E/'native-c2-gamma0-output-well-certificate.json','ef43807b65295cf67e65130609649a3f70fb3e06dc7a960292235e5272ff0963'),
 'well_second':(E/'native-c2-gamma2-output-well-certificate.json','6791463a9b0e6bf4d8bfa9c9b595ef95931ba7808e4ce8c978c443aea1fee6c7'),
 'app':(M/'native-u-ps-gamma8-app-certificate.json','bc99caf62ab30c9f0c0f45ed7eed14cc7600c3c1019342adf88f3d261cc7cb6d'),
 'domains':(H/'native-domain-probe-schema-certificate.json','c4fbb57fa9b71ffa67c8c3b942244719b98b399e94402b8232c924db84950089'),
 'ops':(E/'native-gamma0-congruence-operations-certificate.json','6c1a1f09e6352562dd4fe34e6fc47e26871080eda845e45d440a05826a753f8a')}
L=load(H/'native-u-ps-gamma2-reverse-linked-certificate.json',LP);X=load(K/'x0-full-definition-block-v1.json',XP);O=load(K/'native-c2-whole-witness-coordinate-certificate.json',WP);P=load(K/'native-neighborhood-probe-change-certificate.json',BP);parents={k:load(p,pin)for k,(p,pin)in spec.items()}
# Recover both U formulas from their real enclosing same-witness results.
j=import_(X,X['roots']['X0Constant_X17'])
for z in(19,20,21):_,j=ad(j,z)
for _ in range(5):_,j=im(j)
_,j=both(ex(j,22));_,j=both(ex(j,23));_,j=both(j);_,j=both(j);actualU,_=both(j);assert actualU==import_(X,13199)
s=next(s for s in O['templates']if s['name']=='c2Coordinates_emptySourceHasTypedUConstantMapWitnessFixed');_,j=im(import_(O,s['output']));_,j=both(ex(j,22));payload,_=both(ex(j,23));_,j=both(payload);_,j=both(j);_,j=both(j);oldU,_=both(j);assert oldU==import_(O,18676)
j=actualU
for z in(24,25):_,j=ad(j,z)
_,j=im(j);ps,_=im(j);assert ps==import_(X,12236)
for z in(26,27):_,ps=ad(ps,z)
_,ps=im(ps);_,newp0=im(ps);assert newp0==import_(X,12230)
B=nthconj(newp0,2);assert B==import_(X,11727)
j=oldU
for z in(40,41):_,j=ad(j,z)
_,j=im(j);ps,_=im(j);assert ps==import_(O,7436)
for z in(17,20):_,ps=ad(ps,z)
_,ps=im(ps);_,oldp0=im(ps);assert oldp0==import_(O,7385)
oldgamma=nthconj(oldp0,2);assert oldgamma==import_(O,6716)
common=safe(oldp0,17,26);A=nthconj(common,2);assert A==safe(oldgamma,17,26)==rename_free(oldgamma,17,26)and fv(A)==fv(B)=={1,26}
# Rebuild the precise AND/OR matrix with fixed old binding, then only the scoped changes.
def filter_(row,out,a,b,x=6,y=7):return All(x,All(y,Iff(App(out,x,y),And(App(row,x,y),Or(App(a,x,y),App(b,x,y))))))
def oldclause(row,a,asu,b,bsu,out,osu,x=6,y=7):return All(a,All(asu,I(Well(a,asu),All(b,All(bsu,I(Well(b,bsu),ExD(out,ExD(osu,And(Well(out,osu),filter_(row,out,a,b,x,y))))))))))
assert A==oldclause(26,12,21,3,14,22,23)
middle=oldclause(26,28,29,30,31,32,33,34,35)
def hf(row,out,a,b,d):return ha(d,lambda x,dd:ha(dd,lambda y,ddd:Iff(happ(out,x,y,ddd),And(happ(row,x,y,ddd),Or(happ(a,x,y,ddd),happ(b,x,y,ddd))))))
expected=ha(9,lambda a,d:ha(d,lambda s,dd:I(hw(a,s,dd),ha(dd,lambda b,ddd:ha(ddd,lambda bs,dddd:I(hw(b,bs,dddd),he(dddd,lambda out,d5:he(d5,lambda os,d6:And(hw(out,os,d6),hf(26,out,a,b,d6))))))))))
assert B==expected
# Extract exact subformulas, proving OR left/right orientation without treating OR as primitive.
def fields(j,labels):
 a,asu,b,bsu,out,osu,x,y=labels
 for z in(a,asu):_,j=ad(j,z)
 wa,j=im(j)
 for z in(b,bsu):_,j=ad(j,z)
 wb,j=im(j);_,j=both(ex(j,out));_,j=both(ex(j,osu));wt,fil=both(j);_,j=ad(fil,x);_,matrix=ad(j,y)
 left,right=both(matrix);at,meet=im(left);assert im(right)==(meet,at);ar,choice=both(meet);na,ab=im(choice);aa,ff=im(na);assert ff==F
 return {'WellA':wa,'WellB':wb,'WellT':wt,'Filter':fil,'Matrix':matrix,'AppT':at,'AppR':ar,'Choice':choice,'AppA':aa,'AppB':ab}
oldfields=fields(oldgamma,[12,21,3,14,22,23,6,7]);newfields=fields(B,[28,29,30,31,32,33,34,35]);midfields=fields(middle,[28,29,30,31,32,33,34,35])
sourceids={'WellA':[6540,10037],'WellB':[6672,10861],'WellT':[6563,11618],'Filter':[6691,11702],'Matrix':[6687,11698],'AppT':[6569,11661],'AppR':[6579,11670],'Choice':[6679,11690],'AppA':[6585,11679],'AppB':[6678,11688]}
for key,(oi,ni)in sourceids.items():assert oldfields[key]==import_(O,oi)and newfields[key]==import_(X,ni)
assert oldfields['Choice']==I(Not(oldfields['AppA']),oldfields['AppB'])and newfields['Choice']==I(Not(newfields['AppA']),newfields['AppB'])
assert oldfields['Choice']!=I(Not(oldfields['AppB']),oldfields['AppA'])and newfields['Choice']!=I(Not(newfields['AppB']),newfields['AppA'])
assert midfields['WellA']==Well(28,29)and midfields['WellB']==Well(30,31)and midfields['WellT']==Well(32,33)
for key in('WellA','WellB','WellT'):assert {6,7}<=labs(midfields[key])
# Bind the new native outer/member theorem to this exact scoped reconstruction.
outer=parents['outer'];sc=outer['templates'][-1]
assert outer['templates'][:97]==P['templates']and outer['terms'][:len(P['terms'])]==P['terms']and len(outer['templates'])==98
assert outer['parent_certificate_sha256']==BP and outer['source_witness_sha256']==WP and outer['full_x0_sha256']==XP
assert outer['source_Gamma2_terms']==[6716,11727]and outer['outer_binder_map']=={'12':28,'21':29,'3':30,'14':31,'22':32,'23':33}and outer['filter_only_member_map']=={'6':34,'7':35}
assert {k:import_(outer,v)for k,v in outer['definitions'].items()}=={'OriginalOldGamma2At26':A,'AllOuterMemberAlignedOldGamma2':middle}
assert sc['name']=='alignedMemberOuterOldUPGamma2ToOriginalOldGamma2'and import_(outer,sc['output'])==I(middle,A)
assert len(sc['proof'])==16899 and len(sc['disequalities'])==220 and not sc['parameters']and not sc['guards']
for u,v in sc['disequalities']:assert outer['terms'][u][0]==outer['terms'][v][0]=='NUM'and outer['terms'][u][1]!=outer['terms'][v][1]
# Strict native replay of each of the seven actual parents, never review receipts.
rp=M/'check-native-library-q218.py';RP='b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750';assert hashlib.sha256(rp.read_bytes()).hexdigest()==RP
rb=[]
for st in ast.parse(rp.read_text()).body:
 if isinstance(st,ast.Assign)and isinstance(st.targets[0],ast.Tuple):break
 rb.append(st)
env={'__file__':str(rp)};exec(compile(ast.Module(body=rb,type_ignores=[]),str(rp),'exec'),env);replay=env['ns']['replay'];verified={};parent_summary={}
for key,c in parents.items():
 assert time.monotonic()-START<25 and c['source_pin']==P['source_pin']
 assert not any(r['rule']in('HYP','SUBST','CODE_ALIAS_R00')for s in c['templates']for r in s['proof'])
 done,_,_,_=replay(c);verified[key]=done;parent_summary[key]={'templates':len(done),'rows':sum(len(s['proof'])for s in c['templates'])}
# Three exact Well directions.
well_specs=[('well_param','oldWell28Support29ToActual10037',I(Well(28,29),hw(28,29,11))),('well_second','oldWell30Support31ToActual10861',I(Well(30,31),hw(30,31,13))),('well_output','actual11618ToOldWell32Support33',I(hw(32,33,15),Well(32,33)))]
for key,name,goal in well_specs:
 s=verified[key][name];assert not s['parameters']and not s['guards']and import_(parents[key],s['output'])==goal
app=parents['app'];ROW=app['row_parameter']if 'row_parameter'in app else app['definitions']['row_parameter'];assert app['terms'][ROW][0]=='VAR'
for s in app['templates'][97:]:
 assert s['parameters']==[ROW]and not s['guards'];guards=[]
 for x,y in s['disequalities']:
  if ROW in(x,y):z=y if x==ROW else x;assert app['terms'][z][0]=='NUM';guards.append(app['terms'][z][1])
  else:assert app['terms'][x][0]==app['terms'][y][0]=='NUM'and app['terms'][x][1]!=app['terms'][y][1]
 assert sorted(guards)==[5,36]
 for row in(26,28,30,32):
  v=import_(app,s['output'],[(ROW,N(row))]);assert v in(I(App(row,34,35),happ(row,34,35,17)),I(happ(row,34,35,17),App(row,34,35)))
dc=parents['domains']
for name in('domainProbe2ToFresh','domainFreshToProbe2'):
 s=verified['domains'][name];rr,kk=s['parameters'];assert not s['guards']
 pairs={frozenset((tuple(dc['terms'][a]),tuple(dc['terms'][b])))for a,b in s['disequalities']};vr,vk=tuple(dc['terms'][rr]),tuple(dc['terms'][kk])
 assert pairs=={frozenset(x)for x in[(('NUM',1),('NUM',2)),(('NUM',1),vk),(('NUM',2),vr),(('NUM',2),vk),(vr,vk)]}
 for row in range(28,36):
  actual=Q(row+1,I(R(1,row+1),R(row,row+1)));goal=I(D(row),actual)if name=='domainProbe2ToFresh'else I(actual,D(row));assert import_(dc,s['output'],[(rr,N(row)),(kk,N(row+1))])==goal
ops=parents['ops'];s=verified['ops']['gamma0ImplicationCongruence'];a,aa,b,bb=[R(n,40)for n in range(41,45)]
assert import_(ops,s['output'],zip(s['parameters'],[a,aa,b,bb]))==I(I(aa,a),I(I(b,bb),I(I(a,b),I(aa,bb))))
# Reuse the strict independently written finite-link reader with only these literal root constants changed.
f=next(n for n in ast.parse(ref.read_text()).body if isinstance(n,ast.FunctionDef)and n.name=='check_link')
class ExactRoot(ast.NodeTransformer):
 def visit_Constant(self,n):
  if type(n.value)is int:n.value={124:156,123:155,11894:11727,6941:6716}.get(n.value,n.value)
  elif isinstance(n.value,str):n.value=n.value.replace('Gamma6','Gamma2')
  return n
f=ExactRoot().visit(f);exec(compile(ast.fix_missing_locations(ast.Module(body=[f],type_ignores=[])),str(ref)+'[exact Gamma2 link]','exec'))
calls,gens=check_link(L);assert set(k for k,n,a in calls)==set(spec)
assert {ts[a[0]][1]for k,n,a in calls if k=='app'}=={26,28,30,32}
assert {ts[a[0]][1]for k,n,a in calls if k=='domains'}==set(range(28,36))
for k,n,a in calls:
 if k=='domains':assert ts[a[1]][1]==ts[a[0]][1]+1
for key,name,_ in well_specs:assert any(k==key and n==name for k,n,a in calls)
assert any(k=='outer'and n=='alignedMemberOuterOldUPGamma2ToOriginalOldGamma2'for k,n,a in calls)
negative=[]
def reject(c,label,fn):
 assert time.monotonic()-START<25
 try:fn(c)
 except(AssertionError,KeyError,IndexError,ValueError,TypeError):negative.append(label)
 else:raise AssertionError(('accepted corruption',label))
for mode in('guard_first','guard_mid','guard_last','HYP','SUBST','selfMP','GENforward'):
 c=copy.deepcopy(outer);s=c['templates'][-1]
 if mode.startswith('guard'):del s['disequalities'][{'guard_first':0,'guard_mid':110,'guard_last':219}[mode]]
 elif mode in('HYP','SUBST'):s['proof'][0]['rule']=mode
 elif mode=='selfMP':j,r=next((j,r)for j,r in enumerate(s['proof'])if r['rule']=='MP');r['args'][0]=j
 else:next(r for r in s['proof']if r['rule']=='GEN')['args'][1]=len(s['proof'])
 reject(c,'outer_'+mode,replay)
for idx in(97,98):
 for label in(5,36):
  c=copy.deepcopy(app);s=c['templates'][idx];j=next(j for j,p in enumerate(s['disequalities'])if ROW in p and any(c['terms'][v]==['NUM',label]for v in p));del s['disequalities'][j];reject(c,'app'+str(idx)+'_guard'+str(label),replay)
for mode in('wrongpin','wrongclause','HYP','SUBST','reverse','selfMP','GENforward','GENwrong','wrongWell','wrongApp','forbidden5','forbidden36','shallow','unpaid_outer'):
 c=copy.deepcopy(L)
 def numid(n):
  j=next((j for j,t in enumerate(c['terms'])if t==['NUM',n]),None)
  if j is None:j=len(c['terms']);c['terms'].append(['NUM',n])
  return j
 if mode=='wrongpin':c['parent_pins']['outer']='0'*64
 elif mode=='wrongclause':c['actual_PS_P0_Gamma2'][2]=11524
 elif mode in('HYP','SUBST'):c['proof'][0]['rule']=mode
 elif mode=='reverse':c['output']=c['definitions']['ActualGamma2']
 elif mode=='selfMP':j,r=next((j,r)for j,r in enumerate(c['proof'])if r['rule']=='MP');r['args'][0]=j
 elif mode=='GENforward':next(r for r in c['proof']if r['rule']=='GEN')['args'][1]=156
 elif mode=='GENwrong':next(r for r in c['proof']if r['rule']=='GEN')['args'][0]=numid(26)
 elif mode=='wrongWell':next(r for r in c['proof']if r.get('parent')=='well_param')['parent']='well_output'
 elif mode in('wrongApp','forbidden5','forbidden36'):next(r for r in c['proof']if r.get('parent')=='app')['args'][0]=numid({'wrongApp':28,'forbidden5':5,'forbidden36':36}[mode])
 elif mode=='shallow':c['actual_PS_P0_Gamma2']=[11490,11484,10970]
 else:c['definitions']['AllOuterMemberAlignedOldGamma2']=c['definitions']['OriginalOldGamma2At26']
 reject(c,'link_'+mode,check_link)
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'INDEPENDENT_DEEP_REVERSE_U_PS_GAMMA2_PASS','checker_sha256':hashlib.sha256(CHECKER.read_bytes()).hexdigest(),'certificate_sha256':LP,'note_sha256':NOTE,'source_reader_sha256':REFPIN,'native_reader_sha256':RP,'source_sha256':XP,'old_witness_sha256':WP,'parent_pins':{k:h for k,(p,h)in spec.items()},'native_parents':parent_summary,'source_actual_U_PS_P0_Gamma2':[13199,12236,12230,11727],'source_old_U_PS_P0_Gamma2':[18676,7436,7385,6716],'source_fields':sourceids,'source_choice_encoding':'NOT(AppA) -> AppB','common_old_P0_substitution':[17,26],'free_labels':[1,26],'outer_binder_map':outer['outer_binder_map'],'Filter_only_member_map':outer['filter_only_member_map'],'old_Well_binders6_7_preserved':True,'new_outer_rows':16899,'new_outer_guards':220,'actual_App_rows':[26,28,30,32],'symbolic_App_forbidden':[5,36],'domain_rows':list(range(28,36)),'link_rows':156,'GEN_rows':gens,'negative_controls':negative,'seconds':time.monotonic()-START,'scope':'Exact deep reverse PS Gamma2 only, with full native replay and genuine enclosing source intake. No full P0/P/U/X0, other scope or kernel/resource theorem.'}
assert report['seconds']<25
raw=(json.dumps(report,indent=2)+'\n').encode();assert len(raw)<3*1048576
with(OWN/'deep-reverse-gamma2-independent-check.json').open('xb')as f:f.write(raw)
print(json.dumps({k:v for k,v in report.items()if k not in('native_parents','parent_pins','source_fields')},indent=2))
