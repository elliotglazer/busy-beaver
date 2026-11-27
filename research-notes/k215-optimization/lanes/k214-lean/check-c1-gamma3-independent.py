"""Independent C1 Gamma3 exact source, alpha and finite-link review."""
from pathlib import Path
import ast,hashlib,json,copy,time
OWN=Path(__file__).resolve().parent
prior=OWN/'check-forward-pt-gamma4-independent.py';assert hashlib.sha256(prior.read_bytes()).hexdigest()=='c300c1501edd900b3fb4a9a0f18ba9bc87f2b83f46834229135fcc7a7408f77b'
exec(compile(prior.read_text().split('\nCP=')[0],str(prior)+'[syntax only]','exec'))
E=W/'lanes/equality-seed/full-q-n-calculus';C1PIN='4ff4d4064fb41f21e6b4ca360881751c964aeec0e96ad37a9a7103c3f57c3c86';AP='39b2264ae1ec5c42bb94046fc34131b0e13379e047595ed27c57508259271ebd';XP='07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f';PP='65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c';IP='f4dfe070e8505674f417903643e68635bbe8fc614b711ec4b99171002bb8b5a5'
LP='59ef6ad948a58fe8067e60cb3839d46ea7f8e58c147497b606232f641cafcba3';NOTE='b9cfb00e89ae5484fac06244f1a53a4f473228a292919df4ae4a8b039cbbcb51'
assert sha(E/'native-c1-gamma3-linked-proof.txt')==NOTE
L=load(E/'native-c1-gamma3-linked-certificate.json',LP);O=load(K/'native-c1-whole-witness-coordinate-certificate.json',C1PIN);APC=load(K/'native-c1-whole-p-both-outer-certificate.json',AP);X=load(K/'x0-full-definition-block-v1.json',XP);P=load(K/'native-neighborhood-probe-change-certificate.json',PP);intake=load(K/'c1-common-p0-intake.json',IP)
spec={'outer':(E/'native-c1-gamma3-outer-member-certificate.json','a0da3b2fd40edd9257099357e7db4024a16cb7ddbcff772049781c773f23881f'),'app':(K/'native-c1-gamma2-app-certificate.json','a110cd1b355b244b546782b538c73897b923fa9c81852de72cb57d49fcb25268'),'well_param':(K/'native-c1-gamma0-well_param-certificate.json','6e1a5605040f8910ceea26a2006cfd43ce51a28f0423f50dbd2d8fabccff2eff'),'well_B':(K/'native-c1-gamma2-well_param-certificate.json','5eaadfc9353c025cc7c557a46f2da6c9dbd754f2a4d324f3a6a008d6e19f6215'),'well_output':(K/'native-c1-gamma2-well_output-certificate.json','3c32b29cd589f8e6063d5f6adf090b004bd45e517279db2e645ec9859aada9a6'),'domains':(H/'native-domain-probe-schema-certificate.json','c4fbb57fa9b71ffa67c8c3b942244719b98b399e94402b8232c924db84950089'),'ops':(E/'native-gamma0-congruence-operations-certificate.json','6c1a1f09e6352562dd4fe34e6fc47e26871080eda845e45d440a05826a753f8a')}
parents={k:load(p,h)for k,(p,h)in spec.items()}
# Recover both whole C1 P occurrences from their actual Ex27/Ex28 witness scope.
r=O['templates'][-1];assert r['name']=='c1Coordinates_emptySourceHasTypedUCompositionWitnessFixed';_,j=im(import_(O,r['output']));_,j=both(ex(j,27));bundle,_=both(ex(j,28));_,j=both(bundle);_,j=both(j);oldP,_=both(j);assert oldP==import_(O,7415)
j=import_(X,X['roots']['X0Composition_X17'])
for row,support,n in((19,20,4),(21,22,4),(23,24,3),(25,26,3)):
 for z in(row,support):_,j=ad(j,z)
 for _ in range(n):_,j=im(j)
_,j=im(j);_,j=both(ex(j,27));_,j=both(ex(j,28));_,j=both(j);newP,_=both(j);assert newP==import_(X,7079)
src,alignedP=im(import_(APC,APC['templates'][-1]['output']));assert src==oldP

def pparts(j,ls):
 for z in ls:_,j=ad(j,z)
 _,j=im(j);_,j=im(j);return j
oldp0=pparts(oldP,(17,21));alignedp0=pparts(alignedP,(29,30));newp0=pparts(newP,(29,30));assert oldp0==import_(O,7385)and alignedp0==import_(APC,9149)and newp0==import_(X,7073)
captures=[]
@lru_cache(None)
def safe(j,x,y):
 if x==y or x not in fv(j):return j
 t=ts[j]
 if t[0]=='R':return R(*(y if ts[v][1]==x else ts[v][1]for v in t[1:]))
 if t[0]=='I':return I(safe(t[1],x,y),safe(t[2],x,y))
 assert t[0]=='Q';z=ts[t[1]][1];b=t[2]
 if z==x:return j
 if z==y:
  fresh=1+max({x,y}|set(labs(b)));captures.append([x,y,z,fresh]);return Q(fresh,safe(safe(b,z,fresh),x,y))
 return Q(z,safe(b,x,y))
assert safe(oldp0,17,29)==alignedp0 and captures==[[17,29,29,101]];whole_captures=list(captures)
A=nthconj(alignedp0,3);B=nthconj(newp0,3);assert A==import_(APC,8867)and B==import_(X,6471)and fv(A)==fv(B)=={1,29}
assert intake['clauses'][3]['c1_aligned_old_term']==8867 and intake['clauses'][3]['c1_canonical_term']==6471 and not intake['clauses'][3]['c1_capture_events']
def oldclause(row,a,asu,b,bsu,out,osu,x,y):
 matrix=Iff(App(out,x,y),And(App(row,x,y),And(App(a,x,y),App(b,x,y))))
 result=ExD(out,ExD(osu,And(Well(out,osu),All(x,All(y,matrix)))))
 result=All(b,All(bsu,I(Well(b,bsu),result)))
 return All(a,All(asu,I(Well(a,asu),result)))
assert A==oldclause(29,20,12,22,31,27,28,6,7)
middle=oldclause(29,31,32,33,34,35,36,37,38)
def newclause(row):
 def nd(v):return Q(v+1,I(R(1,v+1),R(v,v+1)))
 def na(v,z):return Q(v,I(nd(v),z))
 def ne(v,z):return Ex(v,And(nd(v),z))
 matrix=Iff(happ(35,37,38,20),And(happ(row,37,38,20),And(happ(31,37,38,20),happ(33,37,38,20))))
 result=ne(35,ne(36,And(hw(35,36,18),na(37,na(38,matrix)))))
 result=na(33,na(34,I(hw(33,34,16),result)))
 return na(31,na(32,I(hw(31,32,14),result)))
assert B==newclause(29)
def fields(j,ls):
 a,asu,b,bsu,out,osu,x,y=ls;ds=[]
 for v in(a,asu):d,j=ad(j,v);ds.append(d)
 wa,j=im(j)
 for v in(b,bsu):d,j=ad(j,v);ds.append(d)
 wb,j=im(j)
 for v in(out,osu):d,j=both(ex(j,v));ds.append(d)
 wt,fil=both(j);d,j=ad(fil,x);ds.append(d);d,mat=ad(j,y);ds.append(d);fw,bw=both(mat);at,meet=im(fw);assert im(bw)==(meet,at);ar,inter=both(meet);aa,ab=both(inter)
 return{'WellA':wa,'WellB':wb,'WellOutput':wt,'Filter':fil,'Matrix':mat,'AppOutput':at,'AppSource':ar,'AppParameterA':aa,'AppParameterB':ab,'domains':ds}
af=fields(A,(20,12,22,31,27,28,6,7));mf=fields(middle,(31,32,33,34,35,36,37,38));bf=fields(B,(31,32,33,34,35,36,37,38))
# Independently expose the real first Alpha capture, before any proof consumption.
captures.clear();assert ts[A][0]=='Q'and ts[ts[A][1]]==('NUM',20)
first=Q(31,safe(ts[A][2],20,31));assert captures==[[20,31,31,101]];first_capture=list(captures)
ff=fields(first,(31,12,22,101,27,28,6,7));assert fv(ff['WellB'])=={1,22,101}
for key in('WellA','WellB','WellOutput'):assert {6,7}<=labs(mf[key])
outer=parents['outer'];sc=outer['templates'][-1];assert len(outer['templates'])==98 and outer['templates'][:97]==P['templates']and outer['terms'][:len(P['terms'])]==P['terms']
assert sc['name']=='c1Gamma3OldToOuterMemberAligned'and not sc['parameters']and not sc['guards']and len(sc['proof'])==16175 and len(sc['disequalities'])==214
assert import_(outer,sc['output'])==I(A,middle)
expect={'OriginalOldGamma3':A,'OuterMemberAlignedOldGamma3':middle,'ActualGamma3':B}
for key in('WellA','WellB','WellOutput','Filter','AppOutput','AppSource','AppParameterA','AppParameterB'):
 expect['Aligned'+key]=mf[key];expect['Actual'+key]=bf[key]
assert {k:import_(outer,v)for k,v in outer['definitions'].items()}==expect
for a,b in sc['disequalities']:assert outer['terms'][a][0]==outer['terms'][b][0]=='NUM'and outer['terms'][a][1]!=outer['terms'][b][1]
rp=M/'check-native-library-q218.py';RP='b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750';assert sha(rp)==RP;body=[]
for st in ast.parse(rp.read_text()).body:
 if isinstance(st,ast.Assign)and isinstance(st.targets[0],ast.Tuple):break
 body.append(st)
env={'__file__':str(rp)};exec(compile(ast.Module(body=body,type_ignores=[]),str(rp),'exec'),env);replay=env['ns']['replay'];verified={};summary={}
for key,c in parents.items():
 assert time.monotonic()-START<25 and c['source_pin']==P['source_pin']
 assert not any(r['rule']in('HYP','SUBST','CODE_ALIAS_R00')for s in c['templates']for r in s['proof'])
 verified[key],_,_,_=replay(c);summary[key]={'templates':len(verified[key]),'rows':sum(len(s['proof'])for s in c['templates'])}
for key,name,goal in [('well_param','c1Gamma0CanonicalWell31_32ToOld',I(bf['WellA'],mf['WellA'])),('well_B','c1Gamma2CanonicalWell33_34ToOld',I(bf['WellB'],mf['WellB'])),('well_output','c1Gamma2OldWell35_36ToCanonical',I(mf['WellOutput'],bf['WellOutput']))]:
 s=verified[key][name];assert not s['parameters']and not s['guards']and import_(parents[key],s['output'])==goal
app=parents['app'];row=app['templates'][-1]['parameters'][0]
for s in app['templates'][97:]:
 assert s['parameters']==[row]and not s['guards'];exclusions=[]
 for a,b in s['disequalities']:
  if row in(a,b):v=b if a==row else a;assert app['terms'][v][0]=='NUM';exclusions.append(app['terms'][v][1])
  else:assert app['terms'][a][0]==app['terms'][b][0]=='NUM'and app['terms'][a][1]!=app['terms'][b][1]
 assert sorted(exclusions)==[5,39]
 for v in(29,31,33,35):assert import_(app,s['output'],[(row,N(v))])in(I(App(v,37,38),happ(v,37,38,20)),I(happ(v,37,38,20),App(v,37,38)))
def check_link(c):
 assert c['parent_pins']=={k:pin for k,(p,pin)in spec.items()}and c['source_P0_Gamma3']==[9149,8867,7073,6471]and c['aligned_c1_p_sha256']==AP and c['full_x0_sha256']==XP and c['whole_witness_sha256']==C1PIN
 seen=[];unique=set()
 for j,t in enumerate(c['terms']):
  assert tuple(t)not in unique;unique.add(tuple(t))
  if t[0]=='NUM':assert len(t)==2 and type(t[1])is int and t[1]>=0;seen.append(mk(*t))
  else:assert t[0]in('I','R','Q','E')and len(t)==3 and all(type(v)is int and 0<=v<j for v in t[1:]);seen.append(mk(t[0],seen[t[1]],seen[t[2]]))
 def loc(v):assert type(v)is int and 0<=v<len(seen);return seen[v]
 assert {k:loc(v)for k,v in c['definitions'].items()}=={'OriginalOldGamma3':A,'OuterMemberAlignedOldGamma3':middle,'ActualGamma3':B}
 assert [(a['row'],a['key'],loc(a['old']),loc(a['actual']))for a in c['app_instances']]==[(v,k,mf[k],bf[k])for v,k in[(29,'AppSource'),(31,'AppParameterA'),(33,'AppParameterB'),(35,'AppOutput')]]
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
 assert len(done)==162 and c['endpoint']==161 and done[-1]==loc(c['output'])==I(A,B)
 return calls,gens
calls,gens=check_link(L);assert set(k for k,n,a in calls)==set(spec)
assert {ts[a[0]][1]for k,n,a in calls if k=='app'}=={29,31,33,35}and {ts[a[0]][1]for k,n,a in calls if k=='domains'}==set(range(31,39))
for k,n,a in calls:
 if k=='domains':assert ts[a[1]][1]==ts[a[0]][1]+1
for rowval in(29,31,33,35):assert len({n for k,n,a in calls if k=='app'and ts[a[0]][1]==rowval})==2
negative=[]
def reject(c,label,fn):
 assert time.monotonic()-START<25
 try:fn(c)
 except(AssertionError,KeyError,IndexError,ValueError,TypeError):negative.append(label)
 else:raise AssertionError(('accepted corruption',label))
for mode in('guard0','guard107','guard213','HYP','SUBST','selfMP','GENforward'):
 c=copy.deepcopy(outer);s=c['templates'][-1]
 if mode.startswith('guard'):del s['disequalities'][int(mode[5:])]
 elif mode in('HYP','SUBST'):s['proof'][0]['rule']=mode
 elif mode=='selfMP':j,r=next((j,r)for j,r in enumerate(s['proof'])if r['rule']=='MP');r['args'][0]=j
 else:next(r for r in s['proof']if r['rule']=='GEN')['args'][1]=len(s['proof'])
 reject(c,'outer_'+mode,replay)
for mode in('wrongpin','union','reverse','HYP','SUBST','selfMP','GENforward','GENwrong','wrongWell','unpaidAlpha','wrongSecondParameter','wrongApp','forbidden5','forbidden39'):
 c=copy.deepcopy(L)
 def numid(n):
  v=next((i for i,t in enumerate(c['terms'])if t==['NUM',n]),None)
  if v is None:v=len(c['terms']);c['terms'].append(['NUM',n])
  return v
 if mode=='wrongpin':c['parent_pins']['app']='0'*64
 elif mode=='union':c['source_P0_Gamma3']=[9149,8831,7073,6431]
 elif mode=='reverse':c['output']=c['definitions']['OriginalOldGamma3']
 elif mode in('HYP','SUBST'):c['proof'][0]['rule']=mode
 elif mode=='selfMP':j,r=next((j,r)for j,r in enumerate(c['proof'])if r['rule']=='MP');r['args'][0]=j
 elif mode=='GENforward':next(r for r in c['proof']if r['rule']=='GEN')['args'][1]=162
 elif mode=='GENwrong':next(r for r in c['proof']if r['rule']=='GEN')['args'][0]=numid(29)
 elif mode=='wrongWell':next(r for r in c['proof']if r.get('parent')=='well_B')['parent']='well_param'
 elif mode=='unpaidAlpha':c['definitions']['OuterMemberAlignedOldGamma3']=c['definitions']['OriginalOldGamma3']
 elif mode=='wrongSecondParameter':c['app_instances'][2]['row']=31
 else:next(r for r in c['proof']if r.get('parent')=='app')['args'][0]=numid({'wrongApp':31,'forbidden5':5,'forbidden39':39}[mode])
 reject(c,'link_'+mode,check_link)
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'INDEPENDENT_C1_GAMMA3_NATIVE_PASS_SHARED_SOURCE_REVIEWS_PENDING','checker_sha256':sha(Path(__file__)),'certificate_sha256':LP,'note_sha256':NOTE,'parent_pins':{k:pin for k,(p,pin)in spec.items()},'native_parents':summary,'source_P0_Gamma3':[9149,8867,7073,6471],'free_labels':[1,29],'whole_P0_capture':whole_captures,'first_Alpha20_to31_capture':first_capture,'intermediate_roles':[31,12,22,101,27,28,6,7],'final_roles':[31,32,33,34,35,36,37,38],'outer_rows':16175,'outer_guards':214,'link_rows':162,'GEN_rows':gens,'App_rows':[29,31,33,35],'App_forbidden':[5,39],'domain_rows':list(range(31,39)),'negative_controls':negative,'seconds':time.monotonic()-START,'scope':'Exact C1 intersection Gamma3 only. Shared App and two new Well source reviews remain with PRA; actual native proofs and exact endpoint consumption replayed here. No whole P0/P/U/X0/kernel claim.'}
assert report['seconds']<25;out=OWN/'c1-gamma3-independent-check.json';out.write_text(json.dumps(report,indent=2)+'\n',encoding='utf-8',newline='\n');print(json.dumps(report));print('receipt_sha256',sha(out))
