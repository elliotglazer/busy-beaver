"""Independent C1 Gamma9: source, paid alpha, new symbolic edge, actual linked proof."""
from pathlib import Path
import ast,copy,hashlib,json,time
OWN=Path(__file__).resolve().parent
src=OWN/'check-c1-gamma8-suppliers-independent.py';assert hashlib.sha256(src.read_bytes()).hexdigest()=='10e141ce7cfd08c190f70d6b9db38e50803ce51b23f2661c2d5e1fa1c54a6e81'
exec(compile(src.read_text(encoding='utf-8-sig').split('\n# Native finite checks')[0],str(src)+'[source only]','exec'))
A=A9;B=B9;aligned_members=M9;oldmiddle=old_clause(29,31,32,33,34,35,36,6,7,30,9)
oldmf=fields8(oldmiddle,(31,32,33,34,35,36,6,7,30));mf=f9;bf=b9
assert safe(nthconj(oldp0,9),17,29)==A and not intake['clauses'][9]['c1_capture_events']
captures.clear();first=Q(31,safe(ts[A][2],20,31));assert captures==[[20,31,31,101]];first_capture=list(captures)
assert fv(fields8(first,(31,12,22,101,27,28,6,7,30))['WellB'])=={1,22,101}
assert mf['AppParameterB']==App(33,37,39)and bf['AppParameterB']==happ(33,37,39,21)
assert fv(mf['AppParameterB'])==fv(bf['AppParameterB'])=={1,33,37,39}
assert mf['AppParameterB']!=App(33,39,38)and mf['AppParameterB']!=App(33,38,39)
assert fv(oldmf['Filter'])==fv(mf['Filter'])=={1,29,31,33,35}
LP='c0a7c585dbfc61e0bb3e47dcab9344ed291d399465dd3f8fa95cfa3b020cde0d';NOTE='e57278cb'
np=K/'native-c1-gamma9-proof.txt';NOTE=sha(np);assert NOTE.startswith('e57278cb')
L=load(K/'native-c1-gamma9-linked-certificate.json',LP)
spec={'outer':(K/'native-c1-gamma9-outer-certificate.json','237a675076e37b9b3706f248045f50d57f3e2c71f2dfc8dcf6d1e539255a79e6'),'filter':(K/'native-c1-gamma9-filter-certificate.json','3f37047be99aa6f43d157c934c04bb07871f246d2e0f304249e4fc86fb172962'),'well_paramA':(K/'native-c1-gamma0-well_param-certificate.json','6e1a5605040f8910ceea26a2006cfd43ce51a28f0423f50dbd2d8fabccff2eff'),'well_paramB':(K/'native-c1-gamma2-well_param-certificate.json','5eaadfc9353c025cc7c557a46f2da6c9dbd754f2a4d324f3a6a008d6e19f6215'),'well_output':(K/'native-c1-gamma2-well_output-certificate.json','3c32b29cd589f8e6063d5f6adf090b004bd45e517279db2e645ec9859aada9a6'),'domains':(H/'native-domain-probe-schema-certificate.json','c4fbb57fa9b71ffa67c8c3b942244719b98b399e94402b8232c924db84950089'),'apps':(K/'native-c1-gamma2-app-certificate.json',SAP),'diagonal':(E/'native-c1-gamma8-inner-diagonal-app-certificate.json',DP8),'edge':(K/'native-c1-gamma9-inner-edge-app-certificate.json','8a86adce5692d81f3954f7d405f45e1bbf7fa6b2d5ee55481075a679832a0985'),'ops':(E/'native-gamma0-congruence-operations-certificate.json','6c1a1f09e6352562dd4fe34e6fc47e26871080eda845e45d440a05826a753f8a')}
parents={k:load(p,pin)for k,(p,pin)in spec.items()}
for key,name,a,b,nrows,ng in [('outer','c1Gamma9OldToOuterAligned',A,oldmiddle,15948,177),('filter','c1Gamma9FilterToMembersAligned',oldmf['Filter'],mf['Filter'],8200,73)]:
 c=parents[key];s=c['templates'][-1]
 assert c['templates'][:97]==P['templates']and c['terms'][:len(P['terms'])]==P['terms']and len(c['templates'])==98
 assert c['source_clause_pair']==[9083,6987]and c['aligned_whole_p_sha256']==AP and c['parent_certificate_sha256']==PP
 assert s['name']==name and not s['parameters']and not s['guards']and len(s['proof'])==nrows and len(s['disequalities'])==ng
 assert import_(c,s['output'])==I(a,b)and {k:import_(c,v)for k,v in c['definitions'].items()}=={'Input':a,'Output':b}
 for x,y in s['disequalities']:assert c['terms'][x][0]==c['terms'][y][0]=='NUM'and c['terms'][x][1]!=c['terms'][y][1]
# Independently reconstruct the claimed new edge rows, then replay the result.
edge=parents['edge'];SP='c578f14bb45918671b36453a7ad3e1dc82dfa1b80375d502dc9376ae0480c541';original_app=load(K/'native-c1-gamma0-app-certificate.json',SP)
mapping={35:37,36:39,37:40,38:41,39:42,40:43,41:44}
assert edge['source_certificate_sha256']==SP and edge['parent_certificate_sha256']==PP and edge['reconstruction_map']=={str(k):v for k,v in mapping.items()}and edge['source_clause_pair']==[9083,6987]
assert edge['templates'][:97]==P['templates']and edge['terms'][:len(P['terms'])]==P['terms']and len(edge['templates'])==99
lookup={tuple(t):i for i,t in enumerate(edge['terms'])}
@lru_cache(None)
def mapped(j):
 t=original_app['terms'][j]
 if t[0]=='NUM':z=('NUM',mapping.get(t[1],t[1]))
 elif t[0]=='VAR':z=('VAR','c1Gamma9App',t[2])
 else:assert t[0]in('R','I','Q','E');z=(t[0],mapped(t[1]),mapped(t[2]))
 assert z in lookup;return lookup[z]
for old,new,name in zip(original_app['templates'][97:],edge['templates'][97:],['c1Gamma9InnerEdgeRowToCanonical','c1Gamma9InnerEdgeCanonicalToRow']):
 assert new['name']==name and new['parameters']==[mapped(v)for v in old['parameters']]and new['output']==mapped(old['output'])and new['endpoint']==old['endpoint']
 for key in('guards','disequalities'):assert new[key]==[[mapped(a),mapped(b)]for a,b in old[key]]
 assert len(old['proof'])==len(new['proof'])
 for a,b in zip(old['proof'],new['proof']):
  assert a['rule']==b['rule']and mapped(a['formula'])==b['formula'];rule=a['rule'];args=a['args']
  if rule=='MP':expect=args
  elif rule=='GEN':expect=[mapped(args[0]),args[1]]
  elif rule=='CALL':expect=[args[0],[mapped(v)for v in args[1]],args[2]]
  elif rule=='R8':expect=[*[mapped(v)for v in args[:4]],args[4]]
  else:expect=[mapped(v)for v in args]
  assert b['args']==expect
row=edge['templates'][97]['parameters'][0]
for forward,s in zip((True,False),edge['templates'][97:]):
 assert s['parameters']==[row]and not s['guards'];excluded=[]
 for a,b in s['disequalities']:
  if row in(a,b):v=b if a==row else a;assert edge['terms'][v][0]=='NUM';excluded.append(edge['terms'][v][1])
  else:assert edge['terms'][a][0]==edge['terms'][b][0]=='NUM'and edge['terms'][a][1]!=edge['terms'][b][1]
 assert sorted(excluded)==[5,40]
 for value in(0,1,31,33,37,38,39,100,4096):
  aa=App(value,37,39);bb=happ(value,37,39,21);assert import_(edge,s['output'],[(row,N(value))])==(I(aa,bb)if forward else I(bb,aa))
assert import_(edge,edge['instances']['33']['old'])==mf['AppParameterB']and import_(edge,edge['instances']['33']['actual'])==bf['AppParameterB']
# All finite parents are read and replayed, including the accepted shared diagonal.
rp=M/'check-native-library-q218.py';assert sha(rp)=='b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750';body=[]
for st in ast.parse(rp.read_text()).body:
 if isinstance(st,ast.Assign)and isinstance(st.targets[0],ast.Tuple):break
 body.append(st)
env={'__file__':str(rp)};exec(compile(ast.Module(body=body,type_ignores=[]),str(rp),'exec'),env);replay=env['ns']['replay'];verified={};summary={}
for key,c in parents.items():
 assert c['source_pin']==P['source_pin']and time.monotonic()-START<25
 assert not any(r['rule']in('HYP','SUBST','ALPHA','CODE_ALIAS_R00')for s in c['templates']for r in s['proof'])
 verified[key],_,_,_=replay(c);summary[key]={'templates':len(verified[key]),'rows':sum(len(s['proof'])for s in c['templates'])}
for key,name,goal in [('well_paramA','c1Gamma0CanonicalWell31_32ToOld',I(bf['WellA'],mf['WellA'])),('well_paramB','c1Gamma2CanonicalWell33_34ToOld',I(bf['WellB'],mf['WellB'])),('well_output','c1Gamma2OldWell35_36ToCanonical',I(mf['WellOutput'],bf['WellOutput']))]:
 s=verified[key][name];assert not s['parameters']and not s['guards']and import_(parents[key],s['output'])==goal
expected_defs={'OldAlignedGamma9':A,'OuterRenamedGamma9':oldmiddle,'ActualGamma9':B,'OldAlignedFilter':oldmf['Filter'],'CanonicalAppsOldDomains':mf['Filter'],'ActualFilter':bf['Filter']}
def check_link(c):
 assert c['parent_pins']=={k:pin for k,(p,pin)in spec.items()}
 assert c['source_terms']=={'aligned_P0':9149,'old_gamma9':9083,'actual_P0':7073,'actual_gamma9':6987}
 assert c['aligned_whole_p_sha256']==AP and c['full_x0_sha256']==XP and c['whole_witness_sha256']==C1PIN
 seen=[];unique=set()
 for j,t in enumerate(c['terms']):
  assert tuple(t)not in unique;unique.add(tuple(t))
  if t[0]=='NUM':assert len(t)==2 and type(t[1])is int and t[1]>=0;seen.append(mk(*t))
  else:assert t[0]in('I','R','Q','E')and len(t)==3 and all(type(v)is int and 0<=v<j for v in t[1:]);seen.append(mk(t[0],seen[t[1]],seen[t[2]]))
 def loc(v):assert type(v)is int and 0<=v<len(seen);return seen[v]
 assert {k:loc(v)for k,v in c['definitions'].items()}==expected_defs
 done=[];calls=[];gens=[]
 for j,r in enumerate(c['proof']):
  if r['rule']=='CALL':
   k=r['parent'];s=verified[k][r['export']];args=[loc(v)for v in r['args']];assert len(args)==len(s['parameters'])and not s['guards'];binding=list(zip(s['parameters'],args))
   for a,b in s['disequalities']:
    aa,bb=ts[import_(parents[k],a,binding)],ts[import_(parents[k],b,binding)];assert aa[0]==bb[0]=='NUM'and aa[1]!=bb[1]
   f=import_(parents[k],s['output'],binding);calls.append((k,r['export'],args))
  elif r['rule']=='MP':
   a,b=r['args'];assert type(a)is type(b)is int and 0<=a<j and 0<=b<j;ant,f=im(done[a]);assert ant==done[b]
  else:assert r['rule']=='GEN';v,p=r['args'];assert type(p)is int and 0<=p<j;v=loc(v);assert ts[v][0]=='NUM';f=mk('Q',v,done[p]);gens.append((j,ts[v][1],p))
  assert loc(r['formula'])==f;done.append(f)
 assert len(done)==224 and c['endpoint']==223 and done[-1]==loc(c['output'])==I(A,B)
 return calls,gens
calls,gens=check_link(L);assert set(k for k,n,a in calls)==set(spec)
for k,want in [('apps',{29,35}),('diagonal',{31}),('edge',{33}),('domains',set(range(31,40)))]:assert {ts[a[0]][1]for p,n,a in calls if p==k}==want
for k,n,a in calls:
 if k=='domains':assert ts[a[1]][1]==ts[a[0]][1]+1
assert set((n,tuple(ts[v][1]for v in a))for k,n,a in calls if k=='ops'and n.startswith('neighborhoodProbe'))=={('neighborhoodProbe100To4096',(37,38)),('neighborhoodProbe4096To100',(37,38))}
assert len(gens)==10 and {v for j,v,p in gens}==set(range(31,40))
negative=[]
def reject(c,label,fn):
 assert time.monotonic()-START<25
 try:fn(c)
 except(AssertionError,KeyError,IndexError,ValueError,TypeError):negative.append(label)
 else:raise AssertionError(('accepted',label))
for idx in(97,98):
 for value in(5,40):
  c=copy.deepcopy(edge);s=c['templates'][idx];j=next(j for j,p in enumerate(s['disequalities'])if row in p and any(c['terms'][v]==['NUM',value]for v in p));del s['disequalities'][j];reject(c,'edge_missing_guard'+str((idx,value)),replay)
 c=copy.deepcopy(edge);c['templates'][idx]['proof'][0]['rule']='SUBST';reject(c,'edge_SUBST'+str(idx),replay)
allowed=[]
for value in(31,37,39,5,40):
 c=copy.deepcopy(edge);local={tuple(t):i for i,t in enumerate(c['terms'])}
 def t(*z):
  if z not in local:local[z]=len(c['terms']);c['terms'].append(list(z))
  return local[z]
 @lru_cache(None)
 def inst(j):
  if j==row:return t('NUM',value)
  z=c['terms'][j];return t(*z)if z[0]in('NUM','VAR')else t(z[0],inst(z[1]),inst(z[2]))
 for s in edge['templates'][97:]:
  out=inst(s['output']);guards=[[inst(a),inst(b)]for a,b in s['disequalities']];guards=[g for g in guards if g[0]!=g[1]]
  c['templates'].append({'name':s['name']+'IndependentAt'+str(value),'parameters':[],'guards':[],'disequalities':guards,'output':out,'proof':[{'rule':'CALL','args':[s['name'],[t('NUM',value)],[]],'formula':out}],'endpoint':0})
 if value in(5,40):reject(c,'edge_actual_forbidden_CALL'+str(value),replay)
 else:replay(c);allowed.append(value)
for key in('outer','filter'):
 for mode in('guard0','lastguard','selfMP'):
  c=copy.deepcopy(parents[key]);s=c['templates'][-1]
  if mode=='guard0':del s['disequalities'][0]
  elif mode=='lastguard':s['disequalities'].pop()
  else:j,r=next((j,r)for j,r in enumerate(s['proof'])if r['rule']=='MP');r['args'][0]=j
  reject(c,key+'_'+mode,replay)
for mode in('source8','wrongpin','reverse','HYP','SUBST','selfMP','GENfuture','GENwrong','wrongWell','unpaidAlpha','unpaidFilter','edgeAsDiagonal','edgeRow','NbReverse','NbCoordinate','domainCollision','edge5','edge40'):
 c=copy.deepcopy(L)
 def numid(n):
  v=next((i for i,t in enumerate(c['terms'])if t==['NUM',n]),None)
  if v is None:v=len(c['terms']);c['terms'].append(['NUM',n])
  return v
 if mode=='source8':c['source_terms']['actual_gamma9']=6881
 elif mode=='wrongpin':c['parent_pins']['edge']='0'*64
 elif mode=='reverse':c['output']=c['definitions']['OldAlignedGamma9']
 elif mode in('HYP','SUBST'):c['proof'][0]['rule']=mode
 elif mode=='selfMP':j,r=next((j,r)for j,r in enumerate(c['proof'])if r['rule']=='MP');r['args'][0]=j
 elif mode=='GENfuture':next(r for r in c['proof']if r['rule']=='GEN')['args'][1]=224
 elif mode=='GENwrong':next(r for r in c['proof']if r['rule']=='GEN')['args'][0]=numid(29)
 elif mode=='wrongWell':next(r for r in c['proof']if r.get('parent')=='well_paramB')['parent']='well_paramA'
 elif mode=='unpaidAlpha':c['definitions']['OuterRenamedGamma9']=c['definitions']['OldAlignedGamma9']
 elif mode=='unpaidFilter':c['definitions']['CanonicalAppsOldDomains']=c['definitions']['OldAlignedFilter']
 elif mode=='edgeAsDiagonal':r=next(r for r in c['proof']if r.get('parent')=='edge');r['parent']='diagonal';r['export']='c1Gamma8InnerDiagonalAppRowToCanonical'
 elif mode=='NbReverse':next(r for r in c['proof']if r.get('export')=='neighborhoodProbe100To4096')['export']='neighborhoodProbe4096To100'
 elif mode=='NbCoordinate':next(r for r in c['proof']if r.get('export')=='neighborhoodProbe100To4096')['args'].reverse()
 elif mode=='domainCollision':r=next(r for r in c['proof']if r.get('parent')=='domains');r['args'][1]=r['args'][0]
 else:next(r for r in c['proof']if r.get('parent')=='edge')['args'][0]=numid({'edgeRow':31,'edge5':5,'edge40':40}[mode])
 reject(c,'link_'+mode,check_link)
r8=OWN/'c1-gamma8-independent-review.json';assert sha(r8)=='51e3f67f59a76d4b8e4e5c866ffbe9e052532b2c28f076f742ca92560514a7a9'
rr=json.loads(r8.read_bytes());assert rr['verdict']=='PASS'and rr['parent_pins']['diag']==DP8
r2=W/'lanes/pra-lean/c1-gamma2-independent-review.txt';assert sha(r2)=='85365e806e789cc0d95945ded3eb092dab9927c2dff32445d4d46651ea925083'
for k in('apps','well_paramB','well_output'):assert spec[k][1]in r2.read_text()
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'INDEPENDENT_C1_GAMMA9_NATIVE_AND_SOURCE_PASS','checker_sha256':sha(Path(__file__)),'certificate_sha256':LP,'note_sha256':NOTE,'parent_pins':{k:pin for k,(p,pin)in spec.items()},'source_pair':[9149,9083,7073,6987],'free_labels':[1,29],'first_Alpha_capture':first_capture,'outer_rows':15948,'outer_guards':177,'filter_rows':8200,'filter_guards':73,'edge_reconstructed_rows':[6210,6216],'edge_members':[37,39],'edge_symbolic_exclusions':[5,40],'edge_actual_allowed_CALL_rows':allowed,'native_parents':summary,'link_rows':224,'GEN_rows':gens,'negative_controls':negative,'seconds':time.monotonic()-START,'scope':'Exact complete Gamma9 native clause and uniform symbolic edge. Full P0/P/U/X0, arithmetic bounds and kernel results are not asserted.'}
assert report['seconds']<25
out=OWN/'c1-gamma9-independent-check.json';out.write_text(json.dumps(report,indent=2)+'\n',encoding='utf-8',newline='\n');print(json.dumps(report));print('receipt_sha256',sha(out))
