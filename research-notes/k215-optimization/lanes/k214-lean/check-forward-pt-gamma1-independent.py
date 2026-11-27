"""Independent forward output-PT Gamma1 native/source audit."""
from pathlib import Path
import hashlib,ast,json,copy,time
OWN=Path(__file__).resolve().parent
prior=OWN/'check-forward-pt-gamma4-independent.py';assert hashlib.sha256(prior.read_bytes()).hexdigest()=='c300c1501edd900b3fb4a9a0f18ba9bc87f2b83f46834229135fcc7a7408f77b'
# Reuse only the checked full-source intake and independent syntax definitions.
# Stop before the prior selected clause or native checks.
exec(compile(prior.read_text().split('\nA=nthconj(whole,4)')[0],str(prior)+'[common PT intake]','exec'))
E=W/'lanes/equality-seed/full-q-n-calculus'
LP='f592bde8cf4808461262d877980c5045e861b923551dddea2a6720f5b57b4ce6';NP1='786eddd6317f3a577c11a0db5e6180f5d7418c5258f52126b758b367b9a4f681'
assert sha(H/'native-u-output-pt-gamma1-forward-linked-proof.txt')==NP1
L=load(H/'native-u-output-pt-gamma1-forward-linked-certificate.json',LP)
spec={'outer':(H/'native-u-output-pt-gamma1-outer-certificate.json','13c67b1644d621b5e76a7085520b4a1d4de3b65b50e69d59263b02633f53ae79'),'well_output':(H/'native-u-output-pt-gamma0-well-certificate.json','bf918273fd4d117c013efc1febcbe45afb4e4e30b6dfcdf2422bc48e1000ab1f'),'well_param':(M/'native-u-ps-gamma6-well-certificate.json','5c4bbd2a8e7c55b26c1b4c21d6785bb4198c18f90d98c1014395bc94e76e586b'),'app':(M/'native-u-ps-gamma8-app-certificate.json','bc99caf62ab30c9f0c0f45ed7eed14cc7600c3c1019342adf88f3d261cc7cb6d'),'domains':(H/'native-domain-probe-schema-certificate.json','c4fbb57fa9b71ffa67c8c3b942244719b98b399e94402b8232c924db84950089'),'ops':(E/'native-gamma0-congruence-operations-certificate.json','6c1a1f09e6352562dd4fe34e6fc47e26871080eda845e45d440a05826a753f8a')}
parents={k:load(p,pin)for k,(p,pin)in spec.items()}
A=nthconj(whole,1);B=nthconj(ap0,1);assert B==import_(X,12484)and nthconj(op0,1)==import_(O,6649)
assert A==safe(import_(O,6649),17,28)==rename_free(import_(O,6649),17,28)and fv(A)==fv(B)=={1,28}
assert import_(T,T['clauses'][1]['old_common_conjunct'])==A and import_(T,T['clauses'][1]['actual_conjunct'])==B and T['clauses'][1]['capture_events']==[]
def oldclause(row,a,asu,out,osu,x,y):return All(a,All(asu,I(Well(a,asu),ExD(out,ExD(osu,And(Well(out,osu),All(x,All(y,Iff(App(out,x,y),And(App(row,x,y),Not(App(a,x,y))))))))))))
assert A==oldclause(28,12,21,22,23,6,7)
middle=oldclause(28,30,31,32,33,34,35)
def newclause(row):return ha(11,lambda a,d:ha(d,lambda s,dd:I(hw(a,s,dd),he(dd,lambda out,d3:he(d3,lambda os,d4:And(hw(out,os,d4),ha(d4,lambda x,d5:ha(d5,lambda y,d6:Iff(happ(out,x,y,d6),And(happ(row,x,y,d6),Not(happ(a,x,y,d6))))))))))))
assert B==newclause(28)
def fields(j,ls):
 a,asu,out,osu,x,y=ls;da,j=ad(j,a);ds,j=ad(j,asu);wa,j=im(j);dt,j=both(ex(j,out));dts,j=both(ex(j,osu));wt,fil=both(j);dx,j=ad(fil,x);dy,mat=ad(j,y);fw,bw=both(mat);at,rhs=im(fw);assert im(bw)==(rhs,at);ar,na=both(rhs);aa,f=im(na);assert f==F;return{'WellParam':wa,'WellOutput':wt,'Filter':fil,'Matrix':mat,'AppT':at,'AppR':ar,'NegAppA':na,'AppA':aa,'domains':[da,ds,dt,dts,dx,dy]}
af=fields(A,(12,21,22,23,6,7));mf=fields(middle,(30,31,32,33,34,35));bf=fields(B,(30,31,32,33,34,35))
assert af['NegAppA']==Not(import_(O,6585))and bf['NegAppA']==Not(bf['AppA'])
assert mf['WellParam']==Well(30,31)and mf['WellOutput']==Well(32,33)
assert {6,7}<=labs(mf['WellParam'])and{6,7}<=labs(mf['WellOutput'])
assert bf['WellParam']==import_(X,10861)and bf['WellOutput']==import_(X,11618)
outer=parents['outer'];s=outer['templates'][-1];assert len(outer['templates'])==98 and outer['templates'][:97]==P['templates']and outer['terms'][:len(P['terms'])]==P['terms']
assert {k:import_(outer,v)for k,v in outer['definitions'].items()}=={'OriginalOutputPTGamma1At28':A,'OuterMemberAlignedOldOutputGamma1':middle}
assert s['name']=='oldOutputPTGamma1ToOuterMemberAligned'and import_(outer,s['output'])==I(A,middle)and not s['parameters']and not s['guards']
assert len(s['proof'])==11332 and len(s['disequalities'])==147
for a,b in s['disequalities']:assert outer['terms'][a][0]==outer['terms'][b][0]=='NUM'and outer['terms'][a][1]!=outer['terms'][b][1]
rp=M/'check-native-library-q218.py';RP='b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750';assert sha(rp)==RP;body=[]
for st in ast.parse(rp.read_text()).body:
 if isinstance(st,ast.Assign)and isinstance(st.targets[0],ast.Tuple):break
 body.append(st)
env={'__file__':str(rp)};exec(compile(ast.Module(body=body,type_ignores=[]),str(rp),'exec'),env);replay=env['ns']['replay'];verified={};summary={}
for key,c in parents.items():
 assert time.monotonic()-START<25 and c['source_pin']==P['source_pin']
 assert not any(r['rule']in('HYP','SUBST','CODE_ALIAS_R00')for sc in c['templates']for r in sc['proof'])
 verified[key],_,_,_=replay(c);summary[key]={'templates':len(verified[key]),'rows':sum(len(sc['proof'])for sc in c['templates'])}
# Inspect actual endpoints of the two Well directions, not their receipt labels.
for key,name,goal in [('well_param','actual10861ToOldWell30Support31',I(bf['WellParam'],mf['WellParam'])),('well_output','oldWell32Support33ToActual11618',I(mf['WellOutput'],bf['WellOutput']))]:
 sc=verified[key][name];assert not sc['parameters']and not sc['guards']and import_(parents[key],sc['output'])==goal
app=parents['app'];row=app['row_parameter']if'row_parameter'in app else app['definitions']['row_parameter'];assert app['terms'][row][0]=='VAR'
for sc in app['templates'][97:]:
 assert sc['parameters']==[row]and not sc['guards'];ex=[]
 for a,b in sc['disequalities']:
  if row in(a,b):v=b if a==row else a;assert app['terms'][v][0]=='NUM';ex.append(app['terms'][v][1])
  else:assert app['terms'][a][0]==app['terms'][b][0]=='NUM'and app['terms'][a][1]!=app['terms'][b][1]
 assert sorted(ex)==[5,36]
 for v in(28,30,32):assert import_(app,sc['output'],[(row,N(v))])in(I(App(v,34,35),happ(v,34,35,17)),I(happ(v,34,35,17),App(v,34,35)))
def check_link(c):
 assert c['parent_pins']=={k:h for k,(p,h)in spec.items()}and c['source_pins']=={'full_x0':XP,'whole_witness':OP,'paid_outer_U':UP,'PT_intake':IP}
 assert c['actual_PT_P0_Gamma1']==[13164,13158,12484]and c['old_P0_Gamma1']==[7385,6649]and c['paid_old_PT']==1214 and c['whole_substitution']==[17,28]
 seen=[];unique=set()
 for j,t in enumerate(c['terms']):
  assert tuple(t)not in unique;unique.add(tuple(t))
  if t[0]=='NUM':assert len(t)==2 and type(t[1])is int and t[1]>=0;seen.append(mk(*t))
  else:assert t[0]in('R','E','I','Q')and len(t)==3 and all(type(k)is int and 0<=k<j for k in t[1:]);seen.append(mk(t[0],seen[t[1]],seen[t[2]]))
 def loc(j):assert type(j)is int and 0<=j<len(seen);return seen[j]
 assert {k:loc(v)for k,v in c['definitions'].items()}=={'OriginalOutputPTGamma1At28':A,'OuterMemberAlignedOldOutputGamma1':middle,'ActualOutputPTGamma1_12484':B}
 out=[];calls=[];gens=[]
 for j,r in enumerate(c['proof']):
  if r['rule']=='CALL':
   key=r['parent'];sc=verified[key][r['export']];args=[loc(v)for v in r['args']];assert len(args)==len(sc['parameters'])and not sc['guards'];binding=list(zip(sc['parameters'],args))
   for u,v in sc['disequalities']:
    uu,vv=ts[import_(parents[key],u,binding)],ts[import_(parents[key],v,binding)];assert uu[0]==vv[0]=='NUM'and uu[1]!=vv[1]
   expected=import_(parents[key],sc['output'],binding);calls.append((key,r['export'],args))
  elif r['rule']=='MP':
   a,b=r['args'];assert type(a)is type(b)is int and 0<=a<j and 0<=b<j;ante,expected=im(out[a]);assert ante==out[b]
  else:
   assert r['rule']=='GEN';v,p=r['args'];assert type(p)is int and 0<=p<j;v=loc(v);assert ts[v][0]=='NUM';expected=mk('Q',v,out[p]);gens.append((j,ts[v][1],p))
  assert loc(r['formula'])==expected;out.append(expected)
 assert len(out)==130 and c['endpoint']==129 and out[-1]==loc(c['output'])==I(A,B)
 return calls,gens
calls,gens=check_link(L);assert set(k for k,n,a in calls)==set(spec)
assert {ts[a[0]][1]for k,n,a in calls if k=='app'}=={28,30,32}
assert {ts[a[0]][1]for k,n,a in calls if k=='domains'}==set(range(30,36))
for k,n,a in calls:
 if k=='domains':assert ts[a[1]][1]==ts[a[0]][1]+1
# The parameter App occurs negatively inside the exclusion filter. Both directions
# are genuinely called and context transport pays their changed variance.
assert len({n for k,n,a in calls if k=='app'and ts[a[0]][1]==30})==2
negative=[]
def reject(c,label,fn):
 assert time.monotonic()-START<25
 try:fn(c)
 except(AssertionError,KeyError,IndexError,ValueError,TypeError):negative.append(label)
 else:raise AssertionError(('accepted corruption',label))
for mode in('guard0','guard73','guard146','HYP','SUBST','selfMP','GENforward'):
 c=copy.deepcopy(outer);s=c['templates'][-1]
 if mode.startswith('guard'):del s['disequalities'][int(mode[5:])]
 elif mode in('HYP','SUBST'):s['proof'][0]['rule']=mode
 elif mode=='selfMP':j,r=next((j,r)for j,r in enumerate(s['proof'])if r['rule']=='MP');r['args'][0]=j
 else:next(r for r in s['proof']if r['rule']=='GEN')['args'][1]=len(s['proof'])
 reject(c,'outer_'+mode,replay)
for mode in('wrong_pin','wrong_scope','wrong_paid_PT','wrong_substitution','reverse','HYP','SUBST','selfMP','GENforward','GENwrong','wrongWell','positive_Gamma0','wrongApp','forbidden5','forbidden36'):
 c=copy.deepcopy(L)
 def numid(n):
  j=next((i for i,t in enumerate(c['terms'])if t==['NUM',n]),None)
  if j is None:j=len(c['terms']);c['terms'].append(['NUM',n])
  return j
 if mode=='wrong_pin':c['parent_pins']['app']='0'*64
 elif mode=='wrong_scope':c['actual_PT_P0_Gamma1']=[12236,12230,11556]
 elif mode=='wrong_paid_PT':c['paid_old_PT']=1163
 elif mode=='wrong_substitution':c['whole_substitution']=[17,26]
 elif mode=='reverse':c['output']=c['definitions']['OriginalOutputPTGamma1At28']
 elif mode in('HYP','SUBST'):c['proof'][0]['rule']=mode
 elif mode=='selfMP':j,r=next((j,r)for j,r in enumerate(c['proof'])if r['rule']=='MP');r['args'][0]=j
 elif mode=='GENforward':next(r for r in c['proof']if r['rule']=='GEN')['args'][1]=130
 elif mode=='GENwrong':next(r for r in c['proof']if r['rule']=='GEN')['args'][0]=numid(28)
 elif mode=='wrongWell':next(r for r in c['proof']if r.get('parent')=='well_param')['parent']='well_output'
 elif mode=='positive_Gamma0':c['actual_PT_P0_Gamma1']=[13164,13158,12452]
 else:next(r for r in c['proof']if r.get('parent')=='app')['args'][0]=numid({'wrongApp':30,'forbidden5':5,'forbidden36':36}[mode])
 reject(c,'link_'+mode,check_link)
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'INDEPENDENT_FORWARD_OUTPUT_PT_GAMMA1_NATIVE_PASS_WELL_SOURCE_REVIEW_PENDING','checker_sha256':sha(Path(__file__)),'certificate_sha256':LP,'note_sha256':NP1,'parent_pins':{k:pin for k,(p,pin)in spec.items()},'native_parents':summary,'source_actual_PT_P0_Gamma1':[13164,13158,12484],'source_old_P0_Gamma1':[7385,6649],'paid_old_PT':1214,'whole_substitution':[17,28],'initial_capture_events':captures,'free_labels':[1,28],'matrix':'App(T,x,y) iff (App(R,x,y) AND NOT App(A,x,y))','outer_rows':11332,'outer_guards':147,'link_rows':130,'GEN_rows':gens,'App_rows':[28,30,32],'App_forbidden':[5,36],'domain_rows':list(range(30,36)),'negative_controls':negative,'seconds':time.monotonic()-START,'pending_source_review':'Reused Wellbf918 source audit belongs to metatheory Gamma0 review. Native proof and exact consumption passed here.','documentary_erratum':'Producer note explicitly corrects inherited GAMMA0 receipt status for the new Gamma1 outer supplier; proof/source identifiers are unambiguous.','scope':'Exact forward output-PT Gamma1 only. No whole PT/U/C2 or kernel claim.'}
assert report['seconds']<25;out=OWN/'forward-pt-gamma1-independent-check.json';out.write_text(json.dumps(report,indent=2)+'\n',encoding='utf-8',newline='\n');print(json.dumps(report));print('receipt_sha256',sha(out))
