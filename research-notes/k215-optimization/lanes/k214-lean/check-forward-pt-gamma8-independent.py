"""Independent exact forward output-PT Gamma8 native/source review."""
from pathlib import Path
import ast,hashlib,json,copy,time
OWN=Path(__file__).resolve().parent
r4=OWN/'check-forward-pt-gamma4-independent.py';assert hashlib.sha256(r4.read_bytes()).hexdigest()=='c300c1501edd900b3fb4a9a0f18ba9bc87f2b83f46834229135fcc7a7408f77b'
exec(compile(r4.read_text().split('\nA=nthconj(whole,4)')[0],str(r4)+'[PT intake]','exec'))
E=W/'lanes/equality-seed/full-q-n-calculus';whole_capture=list(captures)
A=nthconj(whole,8);B=nthconj(ap0,8)
assert nthconj(op0,8)==import_(O,7161)and A==safe(import_(O,7161),17,28)and B==import_(X,12966)
assert fv(A)==fv(B)=={1,28}and import_(T,T['roots']['old_common_P0'])==whole
assert import_(T,T['clauses'][8]['old_common_conjunct'])==A and import_(T,T['clauses'][8]['actual_conjunct'])==B
assert T['whole_capture_events']==whole_capture==[[17,28,28,101]]and T['clauses'][8]['capture_events']==[]
rs=OWN/'check-c1-gamma8-suppliers-independent.py';assert sha(rs)=='10e141ce7cfd08c190f70d6b9db38e50803ce51b23f2661c2d5e1fa1c54a6e81'
fns=[n for n in ast.parse(rs.read_text(encoding='utf-8-sig')).body if isinstance(n,ast.FunctionDef)and n.name in('old_clause','fields8')];assert len(fns)==2;exec(compile(ast.Module(body=fns,type_ignores=[]),str(rs)+'[syntax only]','exec'))
assert A==old_clause(28,12,21,3,14,22,23,6,7,30,8)
middle=old_clause(28,30,31,32,33,34,35,6,7,101,8)
membermiddle=old_clause(28,30,31,32,33,34,35,36,37,38,8)
def canonical_pt8():
 def nd(v):return Q(v+1,I(R(1,v+1),R(v,v+1)))
 def na(v,z):return Q(v,I(nd(v),z))
 def ne(v,z):return Ex(v,And(nd(v),z))
 inner=ne(38,And(happ(30,38,38,20),happ(32,38,37,20)))
 matrix=Iff(happ(34,36,37,19),And(happ(28,36,37,19),And(Nb(36,37,4096),inner)))
 result=ne(34,ne(35,And(hw(34,35,17),na(36,na(37,matrix)))))
 result=na(32,na(33,I(hw(32,33,15),result)))
 return na(30,na(31,I(hw(30,31,13),result)))
assert B==canonical_pt8()
af=fields8(A,(12,21,3,14,22,23,6,7,30));omf=fields8(middle,(30,31,32,33,34,35,6,7,101));mf=fields8(membermiddle,(30,31,32,33,34,35,36,37,38));bf=fields8(B,(30,31,32,33,34,35,36,37,38))
captures.clear();first=Q(30,safe(ts[A][2],12,30));assert captures==[[12,30,30,101]];outer_capture=list(captures)
assert fv(fields8(first,(30,21,3,14,22,23,6,7,101))['AppParameterA'])=={1,30,101}
assert mf['AppParameterA']==App(30,38,38)and bf['AppParameterA']==happ(30,38,38,20)==import_(X,12882)
assert mf['AppParameterB']==App(32,38,37)and bf['AppParameterB']==happ(32,38,37,20)==import_(X,12917)
assert mf['AppParameterB']!=App(32,36,38)
for key in('WellA','WellB','WellOutput'):assert omf[key]==mf[key]and {6,7}<=labs(mf[key])
assert fv(omf['Filter'])==fv(mf['Filter'])=={1,28,30,32,34}
assert bf['WellA']==import_(X,10861)and bf['WellB']==import_(X,11618)and bf['WellOutput']==import_(X,12546)
LP='a12d314ec7bec10133771a2abb5c7465dcc11e0792b93c823bc9f2bbd56e8383';NP='5407c23c454cadddc0c8e0fdf10bcf4f16418e614de41b88f92a22af71a3f224'
assert sha(H/'native-u-output-pt-gamma8-forward-linked-proof.txt')==NP
L=load(H/'native-u-output-pt-gamma8-forward-linked-certificate.json',LP)
spec={'outer':(H/'native-u-output-pt-gamma8-outer-certificate.json','eca7455f697da9ee78898ca3b594f2f20bd9a58e88767e213cb274d693e00609'),'filter':(H/'native-u-output-pt-gamma8-filter-certificate.json','64d4fb5b7390bdd880988f5916f746fbfb0b9ca52df1f093bcd3a1c99aabe947'),'app':(H/'native-u-output-pt-gamma2-app-certificate.json','93b738d3d5cc04769ef52204ba2ebe2cf43068989dc55e5eecba688620b5916e'),'diagonal':(H/'native-u-output-pt-gamma8-diagonal-certificate.json','3ce55ae99e458357f62f10680dc4d0c8ac00daf678026dc9c288248121bb64b2'),'edge':(H/'native-u-output-pt-gamma8-edge-certificate.json','fe017ae396879030ae6efd82158115ab1c505fd210b2238597f1a6ae115003e0'),'well_output':(H/'native-u-output-pt-gamma2-well-certificate.json','de0947cb5ab81d4a80014bcbaebaccaab4ac4e3d6be2a558d7b65689c7d2eb73'),'wellA':(M/'native-u-ps-gamma6-well-certificate.json','5c4bbd2a8e7c55b26c1b4c21d6785bb4198c18f90d98c1014395bc94e76e586b'),'wellB':(M/'native-u-ps-gamma8-well-certificate.json','15f9220440bb25a63bab2848a8e8759202ece59d9c9248b55f3e447ab8ab2788'),'domains':(H/'native-domain-probe-schema-certificate.json','c4fbb57fa9b71ffa67c8c3b942244719b98b399e94402b8232c924db84950089'),'ops':(E/'native-gamma0-congruence-operations-certificate.json','6c1a1f09e6352562dd4fe34e6fc47e26871080eda845e45d440a05826a753f8a')}
parents={k:load(p,pin)for k,(p,pin)in spec.items()}
for key,name,defs,goal,nrows,ng in [('outer','oldOutputPTGamma8ToOuterAligned',{'OldOutputPTGamma8At28':A,'OuterAlignedOldGamma8':middle},I(A,middle),16843,185),('filter','outerAlignedOutputPTGamma8FilterToMembersInnerAligned',{'OuterAlignedOldGamma8Filter':omf['Filter'],'MembersInnerAlignedOldGamma8Filter':mf['Filter']},I(omf['Filter'],mf['Filter']),8139,73)]:
 c=parents[key];s=c['templates'][-1]
 assert c['templates'][:97]==P['templates']and c['terms'][:len(P['terms'])]==P['terms']and len(c['templates'])==98
 assert c['parent_certificate_sha256']==PP and c['source_witness_sha256']==OP and c['full_x0_sha256']==XP
 assert c['source_Gamma8_terms']==[7161,12966]and c['actual_PT_P0']==[13164,13158]and c['paid_old_PT']==1214 and c['whole_substitution']==[17,28]
 assert s['name']==name and not s['parameters']and not s['guards']and import_(c,s['output'])==goal
 assert len(s['proof'])==nrows and len(s['disequalities'])==ng and {k:import_(c,v)for k,v in c['definitions'].items()}==defs
 for a,b in s['disequalities']:assert c['terms'][a][0]==c['terms'][b][0]=='NUM'and c['terms'][a][1]!=c['terms'][b][1]
SP='6a324cff301d9f8e5b3b0fcfba56d18e441a19b0521fe3ed9bed68c601d7c1ba';srcapp=load(E/'native-c2-gamma0-shared-app-certificate.json',SP)
def reconstruct(key,members,instance,field,rawfield,actualfield):
 c=parents[key];mapping={30:members[0],31:members[1],32:39,33:40,34:41,35:42,36:43}
 assert c['templates'][:97]==P['templates']and c['terms'][:len(P['terms'])]==P['terms']and len(c['templates'])==99
 assert c['parent_certificate_sha256']==PP and c['source_certificate_sha256']==SP and c['reconstruction_map']=={str(k):v for k,v in mapping.items()}
 assert c['source_Gamma8_terms']==[7161,12966]and c['actual_PT_P0']==[13164,13158]and c['definitions']['members']==list(members)
 lookup={tuple(t):i for i,t in enumerate(c['terms'])}
 @lru_cache(None)
 def mapped(j):
  t=srcapp['terms'][j]
  if t[0]=='NUM':z=('NUM',mapping.get(t[1],t[1]))
  elif t[0]=='VAR':z=('VAR','outputPTGamma8'+key,t[2])
  else:assert t[0]in('R','I','Q','E');z=(t[0],mapped(t[1]),mapped(t[2]))
  assert z in lookup;return lookup[z]
 for old,new,ending in zip(srcapp['templates'][97:],c['templates'][97:],['OldToActual','ActualToOld']):
  assert new['name']=='outputPTGamma8'+key.title()+ending and new['parameters']==[mapped(v)for v in old['parameters']]and new['output']==mapped(old['output'])and new['endpoint']==old['endpoint']
  for k in('guards','disequalities'):assert new[k]==[[mapped(a),mapped(b)]for a,b in old[k]]
  assert len(new['proof'])==len(old['proof'])
  for a,b in zip(old['proof'],new['proof']):
   assert a['rule']==b['rule']and mapped(a['formula'])==b['formula'];rule=a['rule'];args=a['args']
   if rule=='MP':expected=args
   elif rule=='GEN':expected=[mapped(args[0]),args[1]]
   elif rule=='CALL':expected=[args[0],[mapped(v)for v in args[1]],args[2]]
   elif rule=='R8':expected=[*[mapped(v)for v in args[:4]],args[4]]
   else:expected=[mapped(v)for v in args]
   assert b['args']==expected
 row=c['definitions']['row_parameter']
 for forward,s in zip((True,False),c['templates'][97:]):
  assert s['parameters']==[row]and not s['guards'];excluded=[]
  for a,b in s['disequalities']:
   if row in(a,b):v=b if a==row else a;assert c['terms'][v][0]=='NUM';excluded.append(c['terms'][v][1])
   else:assert c['terms'][a][0]==c['terms'][b][0]=='NUM'and c['terms'][a][1]!=c['terms'][b][1]
  assert sorted(excluded)==[5,39]
  for value in(0,1,30,32,36,37,38,100,4096):
   aa=App(value,*members);bb=happ(value,*members,20);assert import_(c,s['output'],[(row,N(value))])==(I(aa,bb)if forward else I(bb,aa))
 v=c['instances'][str(instance)];assert v['old_clause_term']==rawfield and v['actual_clause_term']==actualfield
 assert import_(c,v['old'])==mf[field]and import_(c,v['actual'])==bf[field]and bf[field]==import_(X,actualfield)
 assert safe(import_(O,rawfield),17,28)==af[field]
 assert [len(s['proof'])for s in c['templates'][97:]]==[6210,6216]
reconstruct('diagonal',(38,38),30,'AppParameterA',7078,12882)
reconstruct('edge',(38,37),32,'AppParameterB',7112,12917)
# Load the same strict native reader used by earlier independent reviews.
rp=M/'check-native-library-q218.py';assert sha(rp)=='b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750';body=[]
for st in ast.parse(rp.read_text()).body:
 if isinstance(st,ast.Assign)and isinstance(st.targets[0],ast.Tuple):break
 body.append(st)
env={'__file__':str(rp)};exec(compile(ast.Module(body=body,type_ignores=[]),str(rp),'exec'),env);replay=env['ns']['replay'];verified={};summary={}
for key,c in parents.items():
 assert c['source_pin']==P['source_pin']and time.monotonic()-START<25
 assert not any(r['rule']in('HYP','SUBST','ALPHA','CODE_ALIAS_R00')for s in c['templates']for r in s['proof'])
 verified[key],_,_,_=replay(c);summary[key]={'templates':len(verified[key]),'rows':sum(len(s['proof'])for s in c['templates'])}
for key,name,goal in [('wellA','actual10861ToOldWell30Support31',I(bf['WellA'],mf['WellA'])),('wellB','actual11618ToOldWell32Support33',I(bf['WellB'],mf['WellB'])),('well_output','oldWell34Support35ToActual12546',I(mf['WellOutput'],bf['WellOutput']))]:
 s=verified[key][name];assert not s['parameters']and not s['guards']and import_(parents[key],s['output'])==goal
for forward,s in zip((True,False),parents['app']['templates'][97:]):
 assert len(s['parameters'])==1 and not s['guards'];row=s['parameters'][0]
 for v,field in[(28,'AppSource'),(34,'AppOutput')]:assert import_(parents['app'],s['output'],[(row,N(v))])==(I(mf[field],bf[field])if forward else I(bf[field],mf[field]))
expected_defs={'ActualGamma8':B,'OuterAlignedOldGamma8':middle,'OldOutputPTGamma8At28':A,'OuterAlignedOldGamma8Filter':omf['Filter'],'MembersInnerAlignedOldGamma8Filter':mf['Filter'],'ActualGamma8Filter':bf['Filter']}
# Reuse the independently authored general closed-link rules, replacing only
# the three exact top-level metadata checks for this different certificate.
lr=OWN/'check-c1-gamma9-independent.py';assert sha(lr)=='40bd66405167ba0a437ba69b9d54143a19875ca8ae0c5f074de5e31214ae3231'
func=next(n for n in ast.parse(lr.read_text(encoding='utf-8-sig')).body if isinstance(n,ast.FunctionDef)and n.name=='check_link')
assert all(isinstance(n,ast.Assert)for n in func.body[:3])
metadata="assert c['parent_pins']=={k:pin for k,(p,pin)in spec.items()}\nassert c['actual_PT_P0_Gamma8']==[13164,13158,12966]and c['old_P_P0_Gamma8']==[7457,7385,7161]\nassert c['paid_old_PT']==1214 and c['whole_substitution']==[17,28]"
func.body=ast.parse(metadata).body+func.body[3:];exec(compile(ast.fix_missing_locations(ast.Module(body=[func],type_ignores=[])),str(lr)+'[exact PT8 metadata]','exec'))
calls,gens=check_link(L);assert set(k for k,n,a in calls)==set(spec)
for k,want in [('app',{28,34}),('diagonal',{30}),('edge',{32}),('domains',set(range(30,39)))]:assert {ts[a[0]][1]for p,n,a in calls if p==k}==want
for k,n,a in calls:
 if k=='domains':assert ts[a[1]][1]==ts[a[0]][1]+1
assert set((n,tuple(ts[v][1]for v in a))for k,n,a in calls if k=='ops'and n.startswith('neighborhoodProbe'))=={('neighborhoodProbe100To4096',(36,37)),('neighborhoodProbe4096To100',(36,37))}
assert len(gens)==10 and {v for j,v,p in gens}==set(range(30,39))
negative=[]
def reject(c,label,fn):
 assert time.monotonic()-START<25
 try:fn(c)
 except(AssertionError,KeyError,IndexError,ValueError,TypeError):negative.append(label)
 else:raise AssertionError(('accepted',label))
actual_allowed={}
for key in('diagonal','edge'):
 cert=parents[key];row=cert['definitions']['row_parameter']
 for idx in(97,98):
  for value in(5,39):
   c=copy.deepcopy(cert);s=c['templates'][idx];j=next(j for j,p in enumerate(s['disequalities'])if row in p and any(c['terms'][v]==['NUM',value]for v in p));del s['disequalities'][j];reject(c,key+'_guard'+str((idx,value)),replay)
 actual_allowed[key]=[]
 for value in(30,38,5,39):
  c=copy.deepcopy(cert);local={tuple(t):i for i,t in enumerate(c['terms'])}
  def t(*z):
   if z not in local:local[z]=len(c['terms']);c['terms'].append(list(z))
   return local[z]
  @lru_cache(None)
  def inst(j):
   if j==row:return t('NUM',value)
   z=c['terms'][j];return t(*z)if z[0]in('NUM','VAR')else t(z[0],inst(z[1]),inst(z[2]))
  for s in cert['templates'][97:]:
   out=inst(s['output']);guards=[[inst(a),inst(b)]for a,b in s['disequalities']];guards=[g for g in guards if g[0]!=g[1]]
   c['templates'].append({'name':s['name']+'IndependentAt'+str(value),'parameters':[],'guards':[],'disequalities':guards,'output':out,'proof':[{'rule':'CALL','args':[s['name'],[t('NUM',value)],[]],'formula':out}],'endpoint':0})
  if value in(5,39):reject(c,key+'_actual_forbidden_CALL'+str(value),replay)
  else:replay(c);actual_allowed[key].append(value)
for key in('outer','filter'):
 for mode in('guard0','lastguard','selfMP'):
  c=copy.deepcopy(parents[key]);s=c['templates'][-1]
  if mode=='guard0':del s['disequalities'][0]
  elif mode=='lastguard':s['disequalities'].pop()
  else:j,r=next((j,r)for j,r in enumerate(s['proof'])if r['rule']=='MP');r['args'][0]=j
  reject(c,key+'_'+mode,replay)
for mode in('wrongsource','wrongpin','wrongsubstitution','reverse','HYP','SUBST','selfMP','GENfuture','GENwrong','wrongWell','unpaidAlpha','unpaidFilter','edgeAsDiagonal','edgeRow','NbReverse','NbCoordinate','domainCollision','diagonal5','diagonal39','edge5','edge39'):
 c=copy.deepcopy(L)
 def numid(n):
  v=next((i for i,t in enumerate(c['terms'])if t==['NUM',n]),None)
  if v is None:v=len(c['terms']);c['terms'].append(['NUM',n])
  return v
 if mode=='wrongsource':c['actual_PT_P0_Gamma8'][-1]=6881
 elif mode=='wrongpin':c['parent_pins']['diagonal']='0'*64
 elif mode=='wrongsubstitution':c['whole_substitution']=[17,26]
 elif mode=='reverse':c['output']=c['definitions']['OldOutputPTGamma8At28']
 elif mode in('HYP','SUBST'):c['proof'][0]['rule']=mode
 elif mode=='selfMP':j,r=next((j,r)for j,r in enumerate(c['proof'])if r['rule']=='MP');r['args'][0]=j
 elif mode=='GENfuture':next(r for r in c['proof']if r['rule']=='GEN')['args'][1]=224
 elif mode=='GENwrong':next(r for r in c['proof']if r['rule']=='GEN')['args'][0]=numid(28)
 elif mode=='wrongWell':next(r for r in c['proof']if r.get('parent')=='wellB')['parent']='wellA'
 elif mode=='unpaidAlpha':c['definitions']['OuterAlignedOldGamma8']=c['definitions']['OldOutputPTGamma8At28']
 elif mode=='unpaidFilter':c['definitions']['MembersInnerAlignedOldGamma8Filter']=c['definitions']['OuterAlignedOldGamma8Filter']
 elif mode=='edgeAsDiagonal':r=next(r for r in c['proof']if r.get('parent')=='edge');r['parent']='diagonal';r['export']='outputPTGamma8DiagonalOldToActual'
 elif mode=='edgeRow':next(r for r in c['proof']if r.get('parent')=='edge')['args'][0]=numid(30)
 elif mode=='NbReverse':next(r for r in c['proof']if r.get('export')=='neighborhoodProbe100To4096')['export']='neighborhoodProbe4096To100'
 elif mode=='NbCoordinate':next(r for r in c['proof']if r.get('export')=='neighborhoodProbe100To4096')['args'].reverse()
 elif mode=='domainCollision':r=next(r for r in c['proof']if r.get('parent')=='domains');r['args'][1]=r['args'][0]
 else:key='diagonal'if mode.startswith('diagonal')else'edge';value=5 if mode.endswith('5')else 39;next(r for r in c['proof']if r.get('parent')==key)['args'][0]=numid(value)
 reject(c,'link_'+mode,check_link)
review=W/'lanes/pra-lean/forward-pt-gamma2-independent-review.txt';assert sha(review)=='7806e4a793282e772f3f63e9eefad5cea7420302e6bd6093a70c9f699ee44ff8';rt=review.read_text()
for key in('app','well_output','wellB'):assert spec[key][1]in rt
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'INDEPENDENT_FORWARD_OUTPUT_PT_GAMMA8_NATIVE_AND_SOURCE_PASS','checker_sha256':sha(Path(__file__)),'certificate_sha256':LP,'note_sha256':NP,'parent_pins':{k:pin for k,(p,pin)in spec.items()},'source_original':[18676,7457,7385,7161],'source_actual':[13199,13164,13158,12966],'paid_old_PT':1214,'whole_substitution':[17,28],'whole_capture':whole_capture,'outer_capture':outer_capture,'old_roles':[12,21,3,14,22,23,6,7,30],'outer_roles':[30,31,32,33,34,35,6,7,101],'final_roles':[30,31,32,33,34,35,36,37,38],'free_labels':[1,28],'outer_rows':16843,'outer_guards':185,'filter_rows':8139,'filter_guards':73,'inner_members':{'diagonal':[38,38],'edge':[38,37]},'inner_reconstructed_rows':[6210,6216],'inner_symbolic_exclusions':[5,39],'inner_actual_allowed_CALL_rows':actual_allowed,'shared_source_review_sha256':sha(review),'native_parents':summary,'link_rows':224,'GEN_rows':gens,'negative_controls':negative,'seconds':time.monotonic()-START,'scope':'Exact forward output-PT Gamma8 and complete symbolic inner suppliers only. No whole PT/P0/U/C2/X0, proof-size or kernel claim.'}
assert report['seconds']<25
out=OWN/'forward-pt-gamma8-independent-check.json';out.write_text(json.dumps(report,indent=2)+'\n',encoding='utf-8',newline='\n');print(json.dumps(report));print('receipt_sha256',sha(out))
