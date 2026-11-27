"""Independent C1 Gamma6 source, symbolic diagonal and finite-link review."""
from pathlib import Path
import ast,copy,hashlib,json,time
OWN=Path(__file__).resolve().parent
prior=OWN/'check-c1-gamma3-independent.py';assert hashlib.sha256(prior.read_bytes()).hexdigest()=='55c1caa4300e3b43f5a7395fb2b0256162aa5ba4968b90c54dc780f903fca514'
# Reuse only independently checked whole-C1 intake and syntax; no prior proof replay.
exec(compile(prior.read_text().split('\nA=nthconj(alignedp0,3)')[0],str(prior)+'[common C1 intake]','exec'))
LP='c9efd35a700111f0f6853406f34b7ac67438387eba428d0fe7a64faca4283b50';NOTE='4cff4365da65af1e1d1424ccb23ad8e0eb4d92aaaf3d9071fca12dd51e30d2d4';assert sha(E/'native-c1-gamma6-linked-proof.txt')==NOTE
L=load(E/'native-c1-gamma6-linked-certificate.json',LP)
spec={'outer':(E/'native-c1-gamma6-outer-member-certificate.json','910bbf12d588e5f8475c2bd2b869d07012c7b5a5df2e9de0b57c8d210cebf949'),'app':(K/'native-c1-gamma0-app-certificate.json','c578f14bb45918671b36453a7ad3e1dc82dfa1b80375d502dc9376ae0480c541'),'diag':(E/'native-c1-gamma6-diagonal-app-certificate.json','2a85273df96caec0cfd6e123a6a0a94e957b34dd88abfd48d203027cffcc4adb'),'well_param':(K/'native-c1-gamma0-well_param-certificate.json','6e1a5605040f8910ceea26a2006cfd43ce51a28f0423f50dbd2d8fabccff2eff'),'well_output':(K/'native-c1-gamma0-well_output-certificate.json','9d2190756f894105f5baa874c2d26050c7c8a7f65cecc487290bac35bf8c0bd8'),'domains':(H/'native-domain-probe-schema-certificate.json','c4fbb57fa9b71ffa67c8c3b942244719b98b399e94402b8232c924db84950089'),'ops':(E/'native-gamma0-congruence-operations-certificate.json','6c1a1f09e6352562dd4fe34e6fc47e26871080eda845e45d440a05826a753f8a')}
parents={k:load(p,pin)for k,(p,pin)in spec.items()}
A=nthconj(alignedp0,6);B=nthconj(newp0,6);assert A==import_(APC,8980)and B==import_(X,6598)and fv(A)==fv(B)=={1,29}
assert A==safe(nthconj(oldp0,6),17,29)and intake['clauses'][6]['c1_aligned_old_term']==8980 and not intake['clauses'][6]['c1_capture_events']
def oldclause(row,a,asu,out,osu,x,y):
 matrix=Iff(App(out,x,y),And(App(row,x,y),App(a,x,x)))
 return All(a,All(asu,I(Well(a,asu),ExD(out,ExD(osu,And(Well(out,osu),All(x,All(y,matrix))))))))
assert A==oldclause(29,20,12,27,28,6,7);middle=oldclause(29,31,32,33,34,35,36)
def newclause(row):
 def nd(v):return Q(v+1,I(R(1,v+1),R(v,v+1)))
 def na(v,z):return Q(v,I(nd(v),z))
 def ne(v,z):return Ex(v,And(nd(v),z))
 matrix=Iff(happ(33,35,36,18),And(happ(row,35,36,18),happ(31,35,35,18)))
 return na(31,na(32,I(hw(31,32,14),ne(33,ne(34,And(hw(33,34,16),na(35,na(36,matrix))))))))
assert B==newclause(29)
def fields(j,ls):
 a,asu,out,osu,x,y=ls;ds=[]
 for v in(a,asu):d,j=ad(j,v);ds.append(d)
 wa,j=im(j)
 for v in(out,osu):d,j=both(ex(j,v));ds.append(d)
 wt,fil=both(j);d,j=ad(fil,x);ds.append(d);d,mat=ad(j,y);ds.append(d);fw,bw=both(mat);at,meet=im(fw);assert im(bw)==(meet,at);ar,aa=both(meet)
 return{'WellParam':wa,'WellOutput':wt,'Filter':fil,'Matrix':mat,'AppOutput':at,'AppSource':ar,'AppParameter':aa,'DiagonalAppParameter':aa,'domains':ds}
af=fields(A,(20,12,27,28,6,7));mf=fields(middle,(31,32,33,34,35,36));bf=fields(B,(31,32,33,34,35,36))
assert fv(mf['AppParameter'])==fv(bf['AppParameter'])=={1,31,35}and mf['AppParameter']==App(31,35,35)and bf['AppParameter']==happ(31,35,35,18)
assert mf['AppParameter']!=App(31,35,36)and mf['AppParameter']!=App(31,36,36)
for k in('WellParam','WellOutput'):assert {6,7}<=labs(mf[k])
outer=parents['outer'];sc=outer['templates'][-1];assert len(outer['templates'])==98 and outer['templates'][:97]==P['templates']and outer['terms'][:len(P['terms'])]==P['terms']
assert sc['name']=='c1Gamma6OldToOuterMemberAligned'and not sc['parameters']and not sc['guards']and len(sc['proof'])==12547 and len(sc['disequalities'])==147 and import_(outer,sc['output'])==I(A,middle)
expect={'OriginalOldGamma6':A,'OuterMemberAlignedOldGamma6':middle,'ActualGamma6':B}
for k in('WellParam','WellOutput','Filter','AppOutput','AppSource','AppParameter'):expect['Aligned'+k]=mf[k];expect['Actual'+k]=bf[k]
assert {k:import_(outer,v)for k,v in outer['definitions'].items()}==expect
for a,b in sc['disequalities']:assert outer['terms'][a][0]==outer['terms'][b][0]=='NUM'and outer['terms'][a][1]!=outer['terms'][b][1]
# Check that every actual descendant row was reconstructed; this is NOT used
# as an inference. The newly reconstructed proof is replayed separately below.
app=parents['app'];diag=parents['diag'];assert diag['templates'][:97]==P['templates']and diag['terms'][:len(P['terms'])]==P['terms']and len(diag['templates'])==99
assert diag['parent_certificate_sha256']==PP and diag['reconstructed_source_sha256']==spec['app'][1]and diag['outer_source_sha256']==spec['outer'][1]
assert diag['source_clause_pair']==[8980,6598]and diag['reconstruction_numeric_map']=={'36':35}and diag['members']==[35,35]
lookup={tuple(t):i for i,t in enumerate(diag['terms'])}
@lru_cache(None)
def mapped(j):
 t=app['terms'][j]
 if t[0]=='NUM':z=('NUM',35 if t[1]==36 else t[1])
 elif t[0]=='VAR'and t[1]=='c1Gamma0App':z=('VAR','c1Gamma6DiagonalApp',t[2])
 elif t[0]in('I','R','E','Q'):z=(t[0],mapped(t[1]),mapped(t[2]))
 else:z=tuple(t)
 assert z in lookup;return lookup[z]
for old,new,name in zip(app['templates'][97:],diag['templates'][97:],['c1Gamma6DiagonalAppRowToCanonical','c1Gamma6CanonicalDiagonalAppToRow']):
 assert new['name']==name and new['parameters']==[mapped(j)for j in old['parameters']]and new['output']==mapped(old['output'])and new['endpoint']==old['endpoint']
 for k in('guards','disequalities'):assert new[k]==[[mapped(a),mapped(b)]for a,b in old[k]]
 assert len(new['proof'])==len(old['proof'])
 for a,b in zip(old['proof'],new['proof']):
  assert a['rule']==b['rule']and mapped(a['formula'])==b['formula'];kind=a['rule'];args=a['args']
  if kind=='MP':expected=args
  elif kind=='GEN':expected=[mapped(args[0]),args[1]]
  elif kind=='CALL':expected=[args[0],[mapped(v)for v in args[1]],args[2]]
  elif kind=='R8':expected=[*[mapped(v)for v in args[:4]],args[4]]
  else:expected=[mapped(v)for v in args]
  assert b['args']==expected
assert [len(s['proof'])for s in diag['templates'][97:]]==[6210,6216]
rp=M/'check-native-library-q218.py';RP='b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750';assert sha(rp)==RP;body=[]
for st in ast.parse(rp.read_text()).body:
 if isinstance(st,ast.Assign)and isinstance(st.targets[0],ast.Tuple):break
 body.append(st)
env={'__file__':str(rp)};exec(compile(ast.Module(body=body,type_ignores=[]),str(rp),'exec'),env);replay=env['ns']['replay'];verified={};summary={}
for key,c in parents.items():
 assert time.monotonic()-START<25 and c['source_pin']==P['source_pin']
 assert not any(r['rule']in('HYP','SUBST','ALPHA','CODE_ALIAS_R00')for s in c['templates']for r in s['proof'])
 verified[key],_,_,_=replay(c);summary[key]={'templates':len(verified[key]),'rows':sum(len(s['proof'])for s in c['templates'])}
for key,name,goal in [('well_param','c1Gamma0CanonicalWell31_32ToOld',I(bf['WellParam'],mf['WellParam'])),('well_output','c1Gamma0OldWell33_34ToCanonical',I(mf['WellOutput'],bf['WellOutput']))]:
 s=verified[key][name];assert not s['parameters']and not s['guards']and import_(parents[key],s['output'])==goal
for key,members,rows in [('app',(35,36),(29,33)),('diag',(35,35),(31,))]:
 c=parents[key];row=c['templates'][-1]['parameters'][0]
 for s in c['templates'][97:]:
  assert s['parameters']==[row]and not s['guards'];exclusions=[]
  for a,b in s['disequalities']:
   if row in(a,b):v=b if a==row else a;assert c['terms'][v][0]=='NUM';exclusions.append(c['terms'][v][1])
   else:assert c['terms'][a][0]==c['terms'][b][0]=='NUM'and c['terms'][a][1]!=c['terms'][b][1]
  assert sorted(exclusions)==[5,37]
  for v in rows:
   aa=App(v,*members);bb=happ(v,*members,18);assert import_(c,s['output'],[(row,N(v))])in(I(aa,bb),I(bb,aa))
assert import_(diag,diag['instances']['31']['old'])==mf['AppParameter']and import_(diag,diag['instances']['31']['actual'])==bf['AppParameter']
# Reuse the independent closed-link reader with only its exact source contract changed.
link_reader=OWN/'check-c1-gamma3-independent.py'
f=next(n for n in ast.parse(link_reader.read_text()).body if isinstance(n,ast.FunctionDef)and n.name=='check_link');code=ast.unparse(f)
code=code.replace('Gamma3','Gamma6').replace('[9149, 8867, 7073, 6471]','[9149, 8980, 7073, 6598]').replace("[(29, 'AppSource'), (31, 'AppParameterA'), (33, 'AppParameterB'), (35, 'AppOutput')]","[(29, 'AppSource'), (33, 'AppOutput'), (31, 'DiagonalAppParameter')]").replace('len(done) == 162','len(done) == 124').replace("c['endpoint'] == 161","c['endpoint'] == 123")
exec(compile(code,str(prior)+'[exact Gamma6 link contract]','exec'))
calls,gens=check_link(L);assert set(k for k,n,a in calls)==set(spec)
assert {ts[a[0]][1]for k,n,a in calls if k=='app'}=={29,33}and {ts[a[0]][1]for k,n,a in calls if k=='diag'}=={31}
assert len({n for k,n,a in calls if k=='diag'})==2 and {ts[a[0]][1]for k,n,a in calls if k=='domains'}==set(range(31,37))
for k,n,a in calls:
 if k=='domains':assert ts[a[1]][1]==ts[a[0]][1]+1
negative=[]
def reject(c,label,fn):
 assert time.monotonic()-START<25
 try:fn(c)
 except(AssertionError,KeyError,IndexError,ValueError,TypeError):negative.append(label)
 else:raise AssertionError(('accepted corruption',label))
for idx in(97,98):
 row=diag['templates'][idx]['parameters'][0]
 for value in(5,37):
  c=copy.deepcopy(diag);s=c['templates'][idx];j=next(j for j,p in enumerate(s['disequalities'])if row in p and any(c['terms'][v]==['NUM',value]for v in p));del s['disequalities'][j];reject(c,'diag'+str(idx)+'missing_guard'+str(value),replay)
 for mode in('SUBST','undeclared','selfMP'):
  c=copy.deepcopy(diag);s=c['templates'][idx]
  if mode=='SUBST':s['proof'][0]['rule']='SUBST'
  elif mode=='undeclared':s['parameters']=[]
  else:j,r=next((j,r)for j,r in enumerate(s['proof'])if r['rule']=='MP');r['args'][0]=j
  reject(c,'diag'+str(idx)+mode,replay)
# Actual native CALL consumers test allowed aliases and reject forbidden rows,
# even without adding a reflexive false inequality to the consumer assumptions.
allowed=[]
for value in(0,1,31,35,36,100,4096,5,37):
 assert time.monotonic()-START<25;c=copy.deepcopy(diag);local={tuple(t):i for i,t in enumerate(c['terms'])};row=diag['row_parameter']
 def t(*z):
  if z not in local:local[z]=len(c['terms']);c['terms'].append(list(z))
  return local[z]
 @lru_cache(None)
 def inst(j):
  if j==row:return t('NUM',value)
  z=c['terms'][j];return t(*z)if z[0]in('NUM','VAR')else t(z[0],inst(z[1]),inst(z[2]))
 for s in diag['templates'][97:]:
  out=inst(s['output']);guards=[[inst(a),inst(b)]for a,b in s['disequalities']];guards=[g for g in guards if g[0]!=g[1]]
  c['templates'].append({'name':s['name']+'IndependentAt'+str(value),'parameters':[],'guards':[],'disequalities':guards,'output':out,'proof':[{'rule':'CALL','args':[s['name'],[t('NUM',value)],[]],'formula':out}],'endpoint':0})
 if value in(5,37):reject(c,'actual_forbidden_CALL'+str(value),replay)
 else:replay(c);allowed.append(value)
for mode in('guard0','guard73','guard146','selfMP'):
 c=copy.deepcopy(outer);s=c['templates'][-1]
 if mode.startswith('guard'):del s['disequalities'][int(mode[5:])]
 else:j,r=next((j,r)for j,r in enumerate(s['proof'])if r['rule']=='MP');r['args'][0]=j
 reject(c,'outer_'+mode,replay)
for mode in('wrongpin','wrongclause','reverse','HYP','SUBST','selfMP','GENforward','GENwrong','wrongWell','unpaidAlpha','ordinaryCast','wrongDiagRow','secondMember','forbidden5','forbidden37'):
 c=copy.deepcopy(L)
 def numid(n):
  v=next((i for i,t in enumerate(c['terms'])if t==['NUM',n]),None)
  if v is None:v=len(c['terms']);c['terms'].append(['NUM',n])
  return v
 if mode=='wrongpin':c['parent_pins']['diag']='0'*64
 elif mode=='wrongclause':c['source_P0_Gamma6']=[9149,9011,7073,6664]
 elif mode=='reverse':c['output']=c['definitions']['OriginalOldGamma6']
 elif mode in('HYP','SUBST'):c['proof'][0]['rule']=mode
 elif mode=='selfMP':j,r=next((j,r)for j,r in enumerate(c['proof'])if r['rule']=='MP');r['args'][0]=j
 elif mode=='GENforward':next(r for r in c['proof']if r['rule']=='GEN')['args'][1]=124
 elif mode=='GENwrong':next(r for r in c['proof']if r['rule']=='GEN')['args'][0]=numid(29)
 elif mode=='wrongWell':next(r for r in c['proof']if r.get('parent')=='well_param')['parent']='well_output'
 elif mode=='unpaidAlpha':c['definitions']['OuterMemberAlignedOldGamma6']=c['definitions']['OriginalOldGamma6']
 elif mode=='ordinaryCast':r=next(r for r in c['proof']if r.get('parent')=='diag');r['parent']='app';r['export']='c1Gamma0AppRowToCanonical'
 elif mode=='secondMember':c['app_instances'][2]['row']=36
 else:next(r for r in c['proof']if r.get('parent')=='diag')['args'][0]=numid({'wrongDiagRow':33,'forbidden5':5,'forbidden37':37}[mode])
 reject(c,'link_'+mode,check_link)
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'INDEPENDENT_C1_GAMMA6_NATIVE_AND_SOURCE_PASS','checker_sha256':sha(Path(__file__)),'certificate_sha256':LP,'note_sha256':NOTE,'parent_pins':{k:pin for k,(p,pin)in spec.items()},'native_parents':summary,'source_P0_Gamma6':[9149,8980,7073,6598],'free_labels':[1,29],'roles_old':[20,12,27,28,6,7],'roles_new':[31,32,33,34,35,36],'diagonal_members':[35,35],'diagonal_free_labels':[1,31,35],'diagonal_rows_reconstructed':[6210,6216],'diagonal_symbolic_forbidden':[5,37],'actual_allowed_native_CALL_rows':allowed,'outer_rows':12547,'outer_guards':147,'link_rows':124,'GEN_rows':gens,'negative_controls':negative,'seconds':time.monotonic()-START,'scope':'Exact C1 first-member diagonal Gamma6 only. Genuine new symbolic native diagonal proofs replayed; no inferred noninjective substitution, whole P0/P/U/X0, arithmetic bound or kernel claim.'}
assert report['seconds']<25;out=OWN/'c1-gamma6-independent-check.json';out.write_text(json.dumps(report,indent=2)+'\n',encoding='utf-8',newline='\n');print(json.dumps(report));print('receipt_sha256',sha(out))
