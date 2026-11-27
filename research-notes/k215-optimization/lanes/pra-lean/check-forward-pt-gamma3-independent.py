"""Independent forward output-PT Gamma3 source and native review."""
from pathlib import Path
from functools import lru_cache
import ast,copy,json,hashlib,time
OWN=Path(__file__).resolve().parent;W=OWN.parents[1]
prior=W/'lanes/k214-lean/check-forward-pt-gamma4-independent.py'
assert hashlib.sha256(prior.read_bytes()).hexdigest()=='c300c1501edd900b3fb4a9a0f18ba9bc87f2b83f46834229135fcc7a7408f77b'
# Reuse only the independent whole-U/PT source intake and syntax definitions.
exec(compile(prior.read_text().split('\nA=nthconj(whole,4)')[0],str(prior)+'[source intake only]','exec'))
E=W/'lanes/equality-seed/full-q-n-calculus'
LP='40da59f636cc44fc87e7c37d4f813daecce3595aef6f33d452662a84021444b7';NP2='a0fcd70c4c5f5741e4b1eea582c763ee88671725a12ebe5b2c4f521a2fc15ac4'
assert sha(H/'native-u-output-pt-gamma3-forward-linked-proof.txt')==NP2
L=load(H/'native-u-output-pt-gamma3-forward-linked-certificate.json',LP)
spec={
'outer':(H/'native-u-output-pt-gamma3-outer-certificate.json','243b2362a9be8a0c1a8441860f1d8a3b8db8ff54b943f1316f29aaca153a9aea'),
'well_output':(H/'native-u-output-pt-gamma2-well-certificate.json','de0947cb5ab81d4a80014bcbaebaccaab4ac4e3d6be2a558d7b65689c7d2eb73'),
'well_param':(M/'native-u-ps-gamma6-well-certificate.json','5c4bbd2a8e7c55b26c1b4c21d6785bb4198c18f90d98c1014395bc94e76e586b'),
'well_second':(M/'native-u-ps-gamma8-well-certificate.json','15f9220440bb25a63bab2848a8e8759202ece59d9c9248b55f3e447ab8ab2788'),
'app':(H/'native-u-output-pt-gamma2-app-certificate.json','93b738d3d5cc04769ef52204ba2ebe2cf43068989dc55e5eecba688620b5916e'),
'domains':(H/'native-domain-probe-schema-certificate.json','c4fbb57fa9b71ffa67c8c3b942244719b98b399e94402b8232c924db84950089'),
'ops':(E/'native-gamma0-congruence-operations-certificate.json','6c1a1f09e6352562dd4fe34e6fc47e26871080eda845e45d440a05826a753f8a')}
parents={k:load(p,pin)for k,(p,pin)in spec.items()}
A=nthconj(whole,3);B=nthconj(ap0,3);assert B==import_(X,12695)and nthconj(op0,3)==import_(O,6756)
assert A==safe(import_(O,6756),17,28)==rename_free(import_(O,6756),17,28)and fv(A)==fv(B)=={1,28}
assert import_(T,T['roots']['old_common_P0'])==whole
assert import_(T,T['clauses'][3]['old_common_conjunct'])==A and import_(T,T['clauses'][3]['actual_conjunct'])==B
assert T['whole_capture_events']==captures==[[17,28,28,101]]and T['clauses'][3]['capture_events']==[]
def oldclause(row,a,asu,b,bsu,out,osu,x,y):
 j=Iff(App(out,x,y),And(App(row,x,y),And(App(a,x,y),App(b,x,y))))
 j=ExD(out,ExD(osu,And(Well(out,osu),All(x,All(y,j)))))
 j=All(b,All(bsu,I(Well(b,bsu),j)))
 return All(a,All(asu,I(Well(a,asu),j)))
assert A==oldclause(28,12,21,3,14,22,23,6,7)
middle=oldclause(28,30,31,32,33,34,35,36,37)
def fields(j,ls):
 a,asu,b,bsu,out,osu,x,y=ls
 da,j=ad(j,a);das,j=ad(j,asu);wa,j=im(j)
 db,j=ad(j,b);dbs,j=ad(j,bsu);wb,j=im(j)
 dt,j=both(ex(j,out));dts,j=both(ex(j,osu));wt,fil=both(j)
 dx,j=ad(fil,x);dy,mat=ad(j,y);fw,bw=both(mat);at,rhs=im(fw);assert im(bw)==(rhs,at)
 ar,ch=both(rhs);aa,ab=both(ch)
 return dict(WellA=wa,WellB=wb,WellT=wt,Filter=fil,Matrix=mat,AppT=at,AppR=ar,AppA=aa,AppB=ab,Choice=ch,domains=[da,das,db,dbs,dt,dts,dx,dy])
af=fields(A,(12,21,3,14,22,23,6,7));mf=fields(middle,(30,31,32,33,34,35,36,37));bf=fields(B,(30,31,32,33,34,35,36,37))
assert af['domains']==[D(v)for v in(12,21,3,14,22,23,6,7)]
assert mf['domains']==[D(v)for v in range(30,38)]
assert bf['domains']==[hd(v,v-18)for v in range(30,38)]
for key,r,s,d,t in [('WellA',30,31,13,10861),('WellB',32,33,15,11618),('WellT',34,35,17,12546)]:
 assert mf[key]==Well(r,s)and bf[key]==hw(r,s,d)==import_(X,t)
 assert{6,7}<=labs(mf[key])
for key,row,ot,nt in [('AppR',28,6579,12598),('AppA',30,6585,12607),('AppB',32,6678,12616),('AppT',34,6569,12589)]:
 assert af[key]==safe(import_(O,ot),17,28)and bf[key]==import_(X,nt)
 assert mf[key]==App(row,36,37)and bf[key]==happ(row,36,37,19)
 assert fv(mf[key])==fv(bf[key])=={1,row,36,37}
assert af['Choice']==safe(import_(O,6719),17,28)and bf['Choice']==import_(X,12658)
assert bf['Choice']==And(bf['AppA'],bf['AppB'])and bf['Choice']!=Or(bf['AppA'],bf['AppB'])
outer=parents['outer'];ws=parents['well_output'];app=parents['app']
for key,n in [('outer',98),('well_output',98),('app',99)]:
 c=parents[key];assert c['parent_certificate_sha256']==PP and len(c['templates'])==n
 assert c['templates'][:97]==P['templates']and c['terms'][:len(P['terms'])]==P['terms']
assert {k:import_(outer,v)for k,v in outer['definitions'].items()}=={'OriginalOutputPTGamma3At28':A,'OuterMemberAlignedOldOutputGamma3':middle}
assert outer['outer_binder_map']=={'12':30,'21':31,'3':32,'14':33,'22':34,'23':35}and outer['filter_only_member_map']=={'6':36,'7':37}
assert{key:import_(ws,val)for key,val in ws['definitions'].items()}=={'OldWell34Support35':mf['WellT'],'ActualWell12546':bf['WellT']}
for c,name,goal,rows,guards in [(outer,'oldOutputPTGamma3ToOuterMemberAligned',I(A,middle),15822,214),(ws,'oldWell34Support35ToActual12546',I(mf['WellT'],bf['WellT']),8722,110)]:
 sc=c['templates'][-1];assert c['roots']==[name]and sc['name']==name and not sc['parameters']and not sc['guards']and import_(c,sc['output'])==goal
 assert len(sc['proof'])==rows and len(sc['disequalities'])==guards
 for x,y in sc['disequalities']:assert c['terms'][x][0]==c['terms'][y][0]=='NUM'and c['terms'][x][1]!=c['terms'][y][1]
 for k,v in [('whole_witness_sha256',OP),('full_x0_sha256',XP),('PT_intake_sha256',IP),('paid_outer_U_sha256',UP)]:assert c[k]==v
 assert c['actual_PT_P0_'+('Gamma3'if c is outer else'Gamma2')]==[13164,13158,12695 if c is outer else 12655]and c['old_P0_'+('Gamma3'if c is outer else'Gamma2')]==[7385,6756 if c is outer else 6716]and c['paid_old_PT']==1214 and c['whole_substitution']==[17,28]
# The App schema parameter is abstracted from actual free row occurrences.
rowid=app['definitions']['row_parameter'];assert app['terms'][rowid][0]=='VAR';rho=mk('VAR','independent','row')
def abstract(j,row):
 contexts=[]
 @lru_cache(None)
 def go(i,env=()):
  z=ts[i]
  if z[0]=='NUM':assert i==F;return i
  if z[0]=='I':return I(go(z[1],env),go(z[2],env))
  if z[0]=='Q':return Q(ts[z[1]][1],go(z[2],(ts[z[1]][1],)+env))
  assert z[0]=='R';vv=[]
  for v in z[1:]:
   if ts[v][1]==row and row not in env:contexts.append(env);vv.append(rho)
   else:vv.append(v)
  return mk('R',*vv)
 result=go(j);assert contexts;return result,{v for en in contexts for v in en}
ga,oldenv=abstract(mf['AppT'],34);gb,newenv=abstract(bf['AppT'],34);assert oldenv=={5}and newenv=={38}
assert app['definitions']['members']==[36,37]and app['source_Gamma2_terms']==[6716,12655]and app['actual_PT_P0']==[13164,13158]
for sc,goal in zip(app['templates'][97:],(I(ga,gb),I(gb,ga))):
 assert sc['parameters']==[rowid]and not sc['guards']and import_(app,sc['output'],[(rowid,rho)])==goal
 assert len(sc['disequalities'])==76;symbolic=[]
 for a,b in sc['disequalities']:
  if rowid in(a,b):z=b if a==rowid else a;assert app['terms'][z][0]=='NUM';symbolic.append(app['terms'][z][1])
  else:assert app['terms'][a][0]==app['terms'][b][0]=='NUM'and app['terms'][a][1]!=app['terms'][b][1]
 assert sorted(symbolic)==[5,38]
for r,k,ot,nt in [(28,'AppR',6579,12598),(30,'AppA',6585,12607),(32,'AppB',6678,12616),(34,'AppT',6569,12589)]:
 inst=app['instances'][str(r)];assert inst['old_clause_term']==ot and inst['actual_clause_term']==nt
 assert import_(app,inst['old'])==mf[k]and import_(app,inst['actual'])==bf[k]
 for sc,goal in zip(app['templates'][97:],(I(mf[k],bf[k]),I(bf[k],mf[k]))):assert import_(app,sc['output'],[(rowid,N(r))])==goal
# Reuse the independent native reader, rejecting its optional code-alias overlay.
rp=E/'review_native_r00_erasure.py';RP='92919e8e1571540dcc260f45f77c9b74a5223fd472f72a2ea059bcb53d4b7b35';assert sha(rp)==RP;body=[]
for st in ast.parse(rp.read_text()).body:
 if isinstance(st,ast.Assign)and isinstance(st.targets[0],ast.Tuple):break
 body.append(st)
env={'__file__':str(rp)};exec(compile(ast.Module(body=body,type_ignores=[]),str(rp),'exec'),env);replay=env['ns']['replay'];verified={};summary={}
for key,c in parents.items():
 assert time.monotonic()-START<25 and c['source_pin']==P['source_pin']
 assert not any(r['rule']in('HYP','SUBST','ALPHA','CODE_ALIAS_R00')for sc in c['templates']for r in sc['proof'])
 verified[key],_,_,_=replay(c);summary[key]={'templates':len(verified[key]),'rows':sum(len(sc['proof'])for sc in c['templates'])}
for key,name,goal in [('well_param','actual10861ToOldWell30Support31',I(bf['WellA'],mf['WellA'])),('well_second','actual11618ToOldWell32Support33',I(bf['WellB'],mf['WellB'])),('well_output','oldWell34Support35ToActual12546',I(mf['WellT'],bf['WellT']))]:
 sc=verified[key][name];assert not sc['parameters']and not sc['guards']and import_(parents[key],sc['output'])==goal
 for x,y in sc['disequalities']:assert parents[key]['terms'][x][0]==parents[key]['terms'][y][0]=='NUM'and parents[key]['terms'][x][1]!=parents[key]['terms'][y][1]
# Verify operations' exact variance before consuming them in the link.
ops=parents['ops'];sc=verified['ops']['gamma0ImplicationCongruence'];p,pp,q,qq=[R(n,50)for n in range(51,55)]
assert import_(ops,sc['output'],zip(sc['parameters'],[p,pp,q,qq]))==I(I(pp,p),I(I(q,qq),I(I(p,q),I(pp,qq))))
sc=verified['ops']['composition'];assert import_(ops,sc['output'],zip(sc['parameters'],[p,q,qq]))==I(I(p,q),I(I(q,qq),I(p,qq)))
sc=verified['ops']['distribution'];assert import_(ops,sc['output'],zip(sc['parameters'],[p,q,N(60)]))==I(Q(60,I(p,q)),I(Q(60,p),Q(60,q)))
def check_link(c):
 assert c['parent_pins']=={k:h for k,(p,h)in spec.items()}and c['source_pins']=={'full_x0':XP,'whole_witness':OP,'paid_outer_U':UP,'PT_intake':IP}
 assert c['actual_PT_P0_Gamma3']==[13164,13158,12695]and c['old_P0_Gamma3']==[7385,6756]and c['paid_old_PT']==1214 and c['whole_substitution']==[17,28]
 seen=[];unique=set()
 for j,t in enumerate(c['terms']):
  assert tuple(t)not in unique;unique.add(tuple(t))
  if t[0]=='NUM':assert len(t)==2 and type(t[1])is int and t[1]>=0;seen.append(mk(*t))
  else:assert t[0]in('R','E','I','Q')and len(t)==3 and all(type(k)is int and 0<=k<j for k in t[1:]);seen.append(mk(t[0],seen[t[1]],seen[t[2]]))
 def loc(j):assert type(j)is int and 0<=j<len(seen);return seen[j]
 assert{k:loc(v)for k,v in c['definitions'].items()}=={'OriginalOutputPTGamma3At28':A,'OuterMemberAlignedOldOutputGamma3':middle,'ActualOutputPTGamma3_12695':B}
 out=[];calls=[];gens=[]
 for j,r in enumerate(c['proof']):
  if r['rule']=='CALL':
   key=r['parent'];name=r['export'];assert name in set(parents[key]['roots'])|({'composition','distribution'}if key=='ops'else set())
   sc=verified[key][name];args=[loc(v)for v in r['args']];assert len(args)==len(sc['parameters'])and not sc['guards'];binding=list(zip(sc['parameters'],args))
   for u,v in sc['disequalities']:
    uu,vv=ts[import_(parents[key],u,binding)],ts[import_(parents[key],v,binding)];assert uu[0]==vv[0]=='NUM'and uu[1]!=vv[1]
   expected=import_(parents[key],sc['output'],binding);calls.append((key,name,args))
  elif r['rule']=='MP':
   a,b=r['args'];assert type(a)is type(b)is int and 0<=a<j and 0<=b<j;ante,expected=im(out[a]);assert ante==out[b]
  else:
   assert r['rule']=='GEN';v,p=r['args'];assert type(p)is int and 0<=p<j;v=loc(v);assert ts[v][0]=='NUM';expected=mk('Q',v,out[p]);gens.append((j,ts[v][1],p))
  assert loc(r['formula'])==expected;out.append(expected)
 assert len(out)==162 and c['endpoint']==161 and out[-1]==loc(c['output'])==I(A,B)
 return calls,gens
calls,gens=check_link(L);assert set(k for k,n,a in calls)==set(spec)
assert sorted((n,ts[a[0]][1])for k,n,a in calls if k=='app')==sorted((n,r)for n in app['roots']for r in(28,30,32,34))
assert sorted(v for _,v,_ in gens)==list(range(30,38))
for k,n,a in calls:
 if k=='domains':
  v=ts[a[0]][1];assert ts[a[1]][1]==v+1
  assert n==('domainProbe2ToFresh'if v in(34,35)else'domainFreshToProbe2')
assert{ts[a[0]][1]for k,n,a in calls if k=='domains'}==set(range(30,38))
negative=[]
def reject(c,label,fn):
 assert time.monotonic()-START<25
 try:fn(c)
 except(AssertionError,KeyError,IndexError,ValueError,TypeError):negative.append(label)
 else:raise AssertionError(('accepted corruption',label))
for key in('outer','well_output'):
 for mode in('guard0','guardlast','SUBST','selfMP','GENforward'):
  c=copy.deepcopy(parents[key]);s=c['templates'][-1]
  if mode=='guard0':del s['disequalities'][0]
  elif mode=='guardlast':s['disequalities'].pop()
  elif mode=='SUBST':s['proof'][0]['rule']='SUBST'
  elif mode=='selfMP':j,r=next((j,r)for j,r in enumerate(s['proof'])if r['rule']=='MP');r['args'][0]=j
  else:next(r for r in s['proof']if r['rule']=='GEN')['args'][1]=len(s['proof'])
  reject(c,key+'_'+mode,replay)
for si in(97,98):
 for value in(5,38):
  c=copy.deepcopy(app);s=c['templates'][si];i=next(i for i,(x,y)in enumerate(s['disequalities'])if rowid in(x,y)and any(c['terms'][z]==['NUM',value]for z in(x,y)));s['disequalities'].pop(i)
  reject(c,'App'+str(si)+'_missing_row_guard'+str(value),replay)
 c=copy.deepcopy(app);c['templates'][si]['parameters']=[];reject(c,'App'+str(si)+'_undeclared_parameter',replay)
for mode in('wrong_pin','wrong_scope','wrong_paid_PT','wrong_substitution','reverse','HYP','SUBST','selfMP','GENforward','GENwrong','wrongWell','intersection_to_union','wrongApp','forbidden5','forbidden38'):
 c=copy.deepcopy(L)
 def numid(n):
  j=next((i for i,t in enumerate(c['terms'])if t==['NUM',n]),None)
  if j is None:j=len(c['terms']);c['terms'].append(['NUM',n])
  return j
 if mode=='wrong_pin':c['parent_pins']['app']='0'*64
 elif mode=='wrong_scope':c['actual_PT_P0_Gamma3']=[12236,12230,11723]
 elif mode=='wrong_paid_PT':c['paid_old_PT']=1163
 elif mode=='wrong_substitution':c['whole_substitution']=[17,26]
 elif mode=='reverse':c['output']=c['definitions']['OriginalOutputPTGamma3At28']
 elif mode in('HYP','SUBST'):c['proof'][0]['rule']=mode
 elif mode=='selfMP':j,r=next((j,r)for j,r in enumerate(c['proof'])if r['rule']=='MP');r['args'][0]=j
 elif mode=='GENforward':next(r for r in c['proof']if r['rule']=='GEN')['args'][1]=162
 elif mode=='GENwrong':next(r for r in c['proof']if r['rule']=='GEN')['args'][0]=numid(28)
 elif mode=='wrongWell':next(r for r in c['proof']if r.get('parent')=='well_param')['parent']='well_output'
 elif mode=='intersection_to_union':c['actual_PT_P0_Gamma3']=[13164,13158,12655]
 else:next(r for r in c['proof']if r.get('parent')=='app')['args'][0]=numid({'wrongApp':30,'forbidden5':5,'forbidden38':38}[mode])
 reject(c,'link_'+mode,check_link)
assert len(ts)<50000 and time.monotonic()-START<25
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'INDEPENDENT_FORWARD_OUTPUT_PT_GAMMA3_PASS','checker_sha256':sha(Path(__file__)),'certificate_sha256':LP,'note_sha256':NP2,'parent_pins':{k:pin for k,(p,pin)in spec.items()},'native_parents':summary,'source_actual_PT_P0_Gamma3':[13164,13158,12695],'source_old_P0_Gamma3':[7385,6756],'paid_old_PT':1214,'whole_substitution':[17,28],'initial_capture_events':captures,'free_labels':[1,28],'matrix':'App(T,x,y) iff (App(R,x,y) AND (App(A,x,y) AND App(B,x,y)))','link_rows':162,'GEN_rows':gens,'App_rows':[28,30,32,34],'App_forbidden':[5,38],'domain_rows':list(range(30,38)),'negative_controls':negative,'seconds':time.monotonic()-START,'canonical_nodes':len(ts),'scope':'Exact forward output-PT Gamma3, its new outer proof and actual identical shared suppliers. Source binding and finite native replay only; no whole PT/U, machine or kernel claim.'}
p=OWN/'forward-pt-gamma3-independent-check.json';assert not p.exists();p.write_text(json.dumps(report,indent=2)+'\n',encoding='utf-8');print(json.dumps(report,indent=2));print('receipt_sha256',sha(p))
