"""Independent source/row review of C1 Gamma8 outer and two inner App suppliers."""
from pathlib import Path
import ast,copy,hashlib,json,time
OWN=Path(__file__).resolve().parent
reader=OWN/'check-c1-gamma3-independent.py';assert hashlib.sha256(reader.read_bytes()).hexdigest()=='55c1caa4300e3b43f5a7395fb2b0256162aa5ba4968b90c54dc780f903fca514'
exec(compile(reader.read_text().split('\nA=nthconj(alignedp0,3)')[0],str(reader)+'[common intake only]','exec'))
OP8='16c032a2b5fe38d1d627caa39dbeb861602fed982d94374b3422837931d65745'
DP8='e1f12eb53f2954c349e0509e9cb15b4b8893da079588313fc493f68eb10aa4ac'
EP8='a384039de0a066d9981f1751dcff7271bb22bd62c66a1fb9362d7e39f26b8d7e'
SAP='a110cd1b355b244b546782b538c73897b923fa9c81852de72cb57d49fcb25268'
outer=load(E/'native-c1-gamma8-outer-member-certificate.json',OP8)
diag=load(E/'native-c1-gamma8-inner-diagonal-app-certificate.json',DP8)
edge=load(E/'native-c1-gamma8-inner-edge-app-certificate.json',EP8)
source_app=load(K/'native-c1-gamma2-app-certificate.json',SAP)
A=nthconj(alignedp0,8);B=nthconj(newp0,8)
assert A==import_(APC,9047)and B==import_(X,6881)and fv(A)==fv(B)=={1,29}
assert safe(nthconj(oldp0,8),17,29)==A and not intake['clauses'][8]['c1_capture_events']
def old_clause(row,a,asu,b,bsu,out,osu,x,y,z,side):
 edge_xy=(z,y)if side==8 else(x,z)
 inner=ExD(z,And(App(a,z,z),App(b,*edge_xy)))
 matrix=Iff(App(out,x,y),And(App(row,x,y),And(Nb(x,y),inner)))
 result=ExD(out,ExD(osu,And(Well(out,osu),All(x,All(y,matrix)))))
 result=All(b,All(bsu,I(Well(b,bsu),result)))
 return All(a,All(asu,I(Well(a,asu),result)))
def canonical_clause(side):
 def nd(v):return Q(v+1,I(R(1,v+1),R(v,v+1)))
 def na(v,z):return Q(v,I(nd(v),z))
 def ne(v,z):return Ex(v,And(nd(v),z))
 edges=(39,38)if side==8 else(37,39)
 inner=ne(39,And(happ(31,39,39,21),happ(33,*edges,21)))
 matrix=Iff(happ(35,37,38,20),And(happ(29,37,38,20),And(Nb(37,38,4096),inner)))
 result=ne(35,ne(36,And(hw(35,36,18),na(37,na(38,matrix)))))
 result=na(33,na(34,I(hw(33,34,16),result)))
 return na(31,na(32,I(hw(31,32,14),result)))
assert A==old_clause(29,20,12,22,31,27,28,6,7,30,8)
middle=old_clause(29,31,32,33,34,35,36,37,38,39,8)
assert B==canonical_clause(8)
def fields8(j,roles):
 a,asu,b,bsu,out,osu,x,y,z=roles;ds=[]
 for v in(a,asu):d,j=ad(j,v);ds.append(d)
 wa,j=im(j)
 for v in(b,bsu):d,j=ad(j,v);ds.append(d)
 wb,j=im(j)
 for v in(out,osu):d,j=both(ex(j,v));ds.append(d)
 wt,fil=both(j);d,j=ad(fil,x);ds.append(d);d,mat=ad(j,y);ds.append(d)
 fw,bw=both(mat);at,rhs=im(fw);assert im(bw)==(rhs,at)
 ar,rest=both(rhs);nb,inner=both(rest);dz,innerbody=both(ex(inner,z));ds.append(dz);aa,ab=both(innerbody)
 return{'WellA':wa,'WellB':wb,'WellOutput':wt,'Filter':fil,'AppOutput':at,'AppSource':ar,'AppParameterA':aa,'AppParameterB':ab,'Nb':nb,'InnerDomain':dz,'domains':ds}
af=fields8(A,(20,12,22,31,27,28,6,7,30));mf=fields8(middle,(31,32,33,34,35,36,37,38,39));bf=fields8(B,(31,32,33,34,35,36,37,38,39))
captures.clear();first=Q(31,safe(ts[A][2],20,31));assert captures==[[20,31,31,101]];first_capture=list(captures)
assert fv(fields8(first,(31,12,22,101,27,28,6,7,30))['WellB'])=={1,22,101}
assert mf['AppParameterA']==App(31,39,39)and bf['AppParameterA']==happ(31,39,39,21)
assert mf['AppParameterB']==App(33,39,38)and bf['AppParameterB']==happ(33,39,38,21)
assert mf['AppParameterB']!=App(33,37,39)
sc=outer['templates'][-1]
assert outer['source_P0_Gamma8']==[9149,9047,7073,6881]and outer['aligned_c1_p_sha256']==AP and outer['whole_witness_sha256']==C1PIN and outer['full_x0_sha256']==XP
assert len(outer['templates'])==98 and sc['name']=='c1Gamma8OldToOuterMemberAligned'and not sc['parameters']and not sc['guards']and import_(outer,sc['output'])==I(A,middle)
assert len(sc['proof'])==25393 and len(sc['disequalities'])==248
expect={'OriginalOldGamma8':A,'OuterMemberAlignedOldGamma8':middle,'ActualGamma8':B}
for key in('WellA','WellB','WellOutput','Filter','AppOutput','AppSource','AppParameterA','AppParameterB','Nb','InnerDomain'):expect['Aligned'+key]=mf[key];expect['Actual'+key]=bf[key]
assert {k:import_(outer,v)for k,v in outer['definitions'].items()}==expect
for a,b in sc['disequalities']:assert outer['terms'][a][0]==outer['terms'][b][0]=='NUM'and outer['terms'][a][1]!=outer['terms'][b][1]
def reconstruction(c,mapping,newvar,names,members,instance,field):
 assert c['parent_certificate_sha256']==PP and c['reconstructed_source_sha256']==SAP and c['outer_source_sha256']==OP8
 assert c['source_clause_pair']==[9047,6881]and c['members']==list(members)and c['reconstruction_numeric_map']=={str(k):v for k,v in mapping.items()}
 lookup={tuple(t):i for i,t in enumerate(c['terms'])}
 @lru_cache(None)
 def mapped(j):
  t=source_app['terms'][j]
  if t[0]=='NUM':z=('NUM',mapping.get(t[1],t[1]))
  elif t[0]=='VAR'and t[1]=='c1Gamma2App':z=('VAR',newvar,t[2])
  elif t[0]in('I','R','E','Q'):z=(t[0],mapped(t[1]),mapped(t[2]))
  else:z=tuple(t)
  assert z in lookup;return lookup[z]
 assert len(c['templates'])==99
 for old,new,name in zip(source_app['templates'][97:],c['templates'][97:],names):
  assert new['name']==name and new['parameters']==[mapped(j)for j in old['parameters']]and new['output']==mapped(old['output'])and new['endpoint']==old['endpoint']
  for key in('guards','disequalities'):assert new[key]==[[mapped(a),mapped(b)]for a,b in old[key]]
  assert len(old['proof'])==len(new['proof'])
  for a,b in zip(old['proof'],new['proof']):
   assert a['rule']==b['rule']and mapped(a['formula'])==b['formula'];kind=a['rule'];args=a['args']
   if kind=='MP':expected=args
   elif kind=='GEN':expected=[mapped(args[0]),args[1]]
   elif kind=='CALL':expected=[args[0],[mapped(v)for v in args[1]],args[2]]
   elif kind=='R8':expected=[*[mapped(v)for v in args[:4]],args[4]]
   else:expected=[mapped(v)for v in args]
   assert b['args']==expected
 row=c['row_parameter']
 for forward,s in zip((True,False),c['templates'][97:]):
  assert s['parameters']==[row]and not s['guards'];exclusions=[]
  for a,b in s['disequalities']:
   if row in(a,b):v=b if a==row else a;assert c['terms'][v][0]=='NUM';exclusions.append(c['terms'][v][1])
   else:assert c['terms'][a][0]==c['terms'][b][0]=='NUM'and c['terms'][a][1]!=c['terms'][b][1]
  assert sorted(exclusions)==[5,40]
  for value in(0,1,31,33,37,38,39,100,4096):
   aa=App(value,*members);bb=happ(value,*members,21)
   assert import_(c,s['output'],[(row,N(value))])==(I(aa,bb)if forward else I(bb,aa))
 assert import_(c,c['instances'][str(instance)]['old'])==mf[field]and import_(c,c['instances'][str(instance)]['actual'])==bf[field]
 assert [len(s['proof'])for s in c['templates'][97:]]==[6210,6216]
reconstruction(diag,{37:39,38:39,39:40,40:41,41:42,42:43,43:44},'c1Gamma8InnerDiagonalApp',['c1Gamma8InnerDiagonalAppRowToCanonical','c1Gamma8CanonicalInnerDiagonalAppToRow'],(39,39),31,'AppParameterA')
reconstruction(edge,{37:39,39:40,40:41,41:42,42:43,43:44},'c1Gamma8InnerEdgeApp',['c1Gamma8InnerEdgeAppRowToCanonical','c1Gamma8CanonicalInnerEdgeAppToRow'],(39,38),33,'AppParameterB')
# Finish source setup before any native replay. Gamma9's same inner diagonal
# is bound to its actual literal source, without claiming that whole clause.
A9=nthconj(alignedp0,9);B9=nthconj(newp0,9)
assert A9==import_(APC,9083)and B9==import_(X,6987)
assert A9==old_clause(29,20,12,22,31,27,28,6,7,30,9)and B9==canonical_clause(9)
M9=old_clause(29,31,32,33,34,35,36,37,38,39,9)
f9=fields8(M9,(31,32,33,34,35,36,37,38,39));b9=fields8(B9,(31,32,33,34,35,36,37,38,39))
assert f9['AppParameterA']==mf['AppParameterA']and b9['AppParameterA']==bf['AppParameterA']and f9['AppParameterB']!=mf['AppParameterB']
# Native finite checks use the strict independent reader, never a receipt.
rp=M/'check-native-library-q218.py';assert sha(rp)=='b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750';body=[]
for st in ast.parse(rp.read_text()).body:
 if isinstance(st,ast.Assign)and isinstance(st.targets[0],ast.Tuple):break
 body.append(st)
env={'__file__':str(rp)};exec(compile(ast.Module(body=body,type_ignores=[]),str(rp),'exec'),env);replay=env['ns']['replay']
summary={}
for key,c in [('outer',outer),('diagonal',diag),('edge',edge)]:
 assert c['templates'][:97]==P['templates']and c['terms'][:len(P['terms'])]==P['terms']and c['source_pin']==P['source_pin']
 assert not any(r['rule']in('HYP','SUBST','ALPHA','CODE_ALIAS_R00')for s in c['templates']for r in s['proof'])
 done,_,_,_=replay(c);summary[key]={'templates':len(done),'new_rows':[len(s['proof'])for s in c['templates'][97:]]}
negative=[]
def reject(c,label):
 assert time.monotonic()-START<25
 try:replay(c)
 except(AssertionError,KeyError,IndexError,ValueError,TypeError):negative.append(label)
 else:raise AssertionError(('accepted corruption',label))
allowed={}
for key,cert in [('diag',diag),('edge',edge)]:
 for idx in(97,98):
  for value in(5,40):
   c=copy.deepcopy(cert);s=c['templates'][idx];row=c['row_parameter'];j=next(j for j,p in enumerate(s['disequalities'])if row in p and any(c['terms'][v]==['NUM',value]for v in p));del s['disequalities'][j];reject(c,key+'_missing_guard'+str((idx,value)))
  c=copy.deepcopy(cert);c['templates'][idx]['proof'][0]['rule']='SUBST';reject(c,key+'_SUBST'+str(idx))
 # One allowed consumer covers a coincident relation/member label, both directions.
 allowed[key]=[]
 for value in(39,5,40):
  c=copy.deepcopy(cert);local={tuple(t):i for i,t in enumerate(c['terms'])};row=c['row_parameter']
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
  if value in(5,40):reject(c,key+'_forbidden_CALL'+str(value))
  else:replay(c);allowed[key].append(value)
for mode in('guard0','guard247','selfMP','GENfuture'):
 c=copy.deepcopy(outer);s=c['templates'][-1]
 if mode.startswith('guard'):del s['disequalities'][int(mode[5:])]
 elif mode=='selfMP':j,r=next((j,r)for j,r in enumerate(s['proof'])if r['rule']=='MP');r['args'][0]=j
 else:next(r for r in s['proof']if r['rule']=='GEN')['args'][1]=len(s['proof'])
 reject(c,'outer_'+mode)
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'INDEPENDENT_C1_GAMMA8_OUTER_AND_INNER_SUPPLIERS_PASS','checker_sha256':sha(Path(__file__)),'outer_sha256':OP8,'diagonal_sha256':DP8,'edge_sha256':EP8,'reconstructed_source_sha256':SAP,'source_pair':[9149,9047,7073,6881],'Gamma9_diagonal_source_pair':[9149,9083,7073,6987],'Gamma9_diagonal_exact_identity':True,'whole_P0_capture':whole_captures,'first_Alpha_capture':first_capture,'new_roles':[31,32,33,34,35,36,37,38,39],'free_labels':[1,29],'native_parents':summary,'symbolic_excluded_rows':[5,40],'symbolically_checked_rows':[0,1,31,33,37,38,39,100,4096],'actual_allowed_CALL_rows':allowed,'negative_controls':negative,'seconds':time.monotonic()-START,'scope':'Exact Gamma8 outer and symbolic inner suppliers, also exact diagonal consumption identity for Gamma9. No full Gamma8/Gamma9 link or P/U/kernel claim.'}
assert report['seconds']<25
out=OWN/'c1-gamma8-suppliers-independent-check.json';out.write_text(json.dumps(report,indent=2)+'\n',encoding='utf-8',newline='\n');print(json.dumps(report));print('receipt_sha256',sha(out))
