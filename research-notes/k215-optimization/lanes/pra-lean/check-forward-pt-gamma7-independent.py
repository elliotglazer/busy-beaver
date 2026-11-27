"""Independent forward output-PT Gamma7 native/source audit."""
from pathlib import Path
import hashlib,ast,json,copy,time
OWN=Path(__file__).resolve().parent
prior=OWN.parent/'k214-lean/check-forward-pt-gamma4-independent.py';assert hashlib.sha256(prior.read_bytes()).hexdigest()=='c300c1501edd900b3fb4a9a0f18ba9bc87f2b83f46834229135fcc7a7408f77b'
# Reuse only the checked full-source intake and independent syntax definitions.
# Stop before the prior selected clause or native checks.
exec(compile(prior.read_text().split('\nA=nthconj(whole,4)')[0],str(prior)+'[common PT intake]','exec'))
E=W/'lanes/equality-seed/full-q-n-calculus'
LP='3e95befafad56948e72c01febe10fbeedf7e6ea432731203daff0105a829ff15';NP1='d186b8da160f80e41981392c51564f09678c0eb2503265869ba623540eddd3b6'
assert sha(M/'native-u-output-pt-gamma7-forward-linked-proof.txt')==NP1
L=load(M/'native-u-output-pt-gamma7-forward-linked-certificate.json',LP)
spec={'outer':(M/'native-u-output-pt-gamma7-outer-certificate.json','194f60fa96e24df6355d8be69a3e22c203965f97c3e18bdda3127e8f818ab6b1'),'diagonal':(M/'native-u-output-pt-gamma7-diagonal-app-certificate.json','db740bfedf905cb91faa48eb87b166693b5cf871733f6615a58ceb9a921379ea'),'well_output':(H/'native-u-output-pt-gamma0-well-certificate.json','bf918273fd4d117c013efc1febcbe45afb4e4e30b6dfcdf2422bc48e1000ab1f'),'well_param':(M/'native-u-ps-gamma6-well-certificate.json','5c4bbd2a8e7c55b26c1b4c21d6785bb4198c18f90d98c1014395bc94e76e586b'),'app':(M/'native-u-ps-gamma8-app-certificate.json','bc99caf62ab30c9f0c0f45ed7eed14cc7600c3c1019342adf88f3d261cc7cb6d'),'domains':(H/'native-domain-probe-schema-certificate.json','c4fbb57fa9b71ffa67c8c3b942244719b98b399e94402b8232c924db84950089'),'ops':(E/'native-gamma0-congruence-operations-certificate.json','6c1a1f09e6352562dd4fe34e6fc47e26871080eda845e45d440a05826a753f8a')}
parents={k:load(p,pin)for k,(p,pin)in spec.items()}
A=nthconj(whole,7);B=nthconj(ap0,7);assert B==import_(X,12862)and nthconj(op0,7)==import_(O,7015)
assert A==safe(import_(O,7015),17,28)==rename_free(import_(O,7015),17,28)and fv(A)==fv(B)=={1,28}
assert import_(T,T['clauses'][7]['old_common_conjunct'])==A and import_(T,T['clauses'][7]['actual_conjunct'])==B and T['clauses'][7]['capture_events']==[]
def oldclause(row,a,asu,out,osu,x,y):return All(a,All(asu,I(Well(a,asu),ExD(out,ExD(osu,And(Well(out,osu),All(x,All(y,Iff(App(out,x,y),And(App(row,x,y),App(a,y,y)))))))))))
assert A==oldclause(28,12,21,22,23,6,7)
middle=oldclause(28,30,31,32,33,34,35)
def newclause(row):return ha(11,lambda a,d:ha(d,lambda s,dd:I(hw(a,s,dd),he(dd,lambda out,d3:he(d3,lambda os,d4:And(hw(out,os,d4),ha(d4,lambda x,d5:ha(d5,lambda y,d6:Iff(happ(out,x,y,d6),And(happ(row,x,y,d6),happ(a,y,y,d6)))))))))))
assert B==newclause(28)
def fields(j,ls):
 a,asu,out,osu,x,y=ls;da,j=ad(j,a);ds,j=ad(j,asu);wa,j=im(j)
 dt,j=both(ex(j,out));dts,j=both(ex(j,osu));wt,fil=both(j);dx,j=ad(fil,x);dy,mat=ad(j,y)
 fw,bw=both(mat);at,rhs=im(fw);assert im(bw)==(rhs,at);ar,diag=both(rhs)
 return dict(WellParam=wa,WellOutput=wt,Filter=fil,Matrix=mat,AppT=at,AppR=ar,Diagonal=diag,domains=[da,ds,dt,dts,dx,dy])
af=fields(A,(12,21,22,23,6,7));mf=fields(middle,(30,31,32,33,34,35));bf=fields(B,(30,31,32,33,34,35))
assert af['Diagonal']==App(12,7,7)and fv(af['Diagonal'])=={1,12,7}
assert mf['Diagonal']==App(30,35,35)and bf['Diagonal']==happ(30,35,35,17)
assert fv(mf['Diagonal'])==fv(bf['Diagonal'])=={1,30,35}
assert mf['Diagonal']!=App(30,34,34)and bf['Diagonal']!=happ(30,34,34,17)
assert mf['WellParam']==Well(30,31)and mf['WellOutput']==Well(32,33)
assert {6,7}<=labs(mf['WellParam'])and{6,7}<=labs(mf['WellOutput'])
assert bf['WellParam']==hw(30,31,13)==import_(X,10861)and bf['WellOutput']==hw(32,33,15)==import_(X,11618)
assert af['domains']==[D(v)for v in(12,21,22,23,6,7)]and mf['domains']==[D(v)for v in range(30,36)]
assert bf['domains']==[hd(v,v-18)for v in range(30,36)]
for key,row in [('AppR',28),('AppT',32)]:assert mf[key]==App(row,34,35)and bf[key]==happ(row,34,35,17)
outer=parents['outer'];s=outer['templates'][-1];assert len(outer['templates'])==98 and outer['templates'][:97]==P['templates']and outer['terms'][:len(P['terms'])]==P['terms']
assert {k:import_(outer,v)for k,v in outer['definitions'].items()}=={'OriginalOutputPTGamma7At28':A,'OuterMemberAlignedOldOutputGamma7':middle}
assert s['name']=='oldOutputPTGamma7ToOuterMemberAligned'and import_(outer,s['output'])==I(A,middle)and not s['parameters']and not s['guards']
assert len(s['proof'])==12956 and len(s['disequalities'])==147
for a,b in s['disequalities']:assert outer['terms'][a][0]==outer['terms'][b][0]=='NUM'and outer['terms'][a][1]!=outer['terms'][b][1]
rp=E/'review_native_r00_erasure.py';RP='92919e8e1571540dcc260f45f77c9b74a5223fd472f72a2ea059bcb53d4b7b35';assert sha(rp)==RP;body=[]
for st in ast.parse(rp.read_text()).body:
 if isinstance(st,ast.Assign)and isinstance(st.targets[0],ast.Tuple):break
 body.append(st)
env={'__file__':str(rp)};exec(compile(ast.Module(body=body,type_ignores=[]),str(rp),'exec'),env);replay=env['ns']['replay'];verified={};summary={}
for key,c in parents.items():
 assert time.monotonic()-START<25 and c['source_pin']==P['source_pin']
 assert not any(r['rule']in('HYP','SUBST','ALPHA','CODE_ALIAS_R00')for sc in c['templates']for r in sc['proof'])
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
 for v in(28,32):assert import_(app,sc['output'],[(row,N(v))])in(I(App(v,34,35),happ(v,34,35,17)),I(happ(v,34,35,17),App(v,34,35)))
# The new diagonal schema is verified symbolically at exactly the second member.
diag=parents['diagonal'];assert len(diag['templates'])==99 and diag['templates'][:97]==P['templates']and diag['terms'][:len(P['terms'])]==P['terms']
assert diag['parent_certificate_sha256']==PP and diag['source_certificate_sha256']==spec['app'][1]and diag['reconstruction_map']=={'34':35}
assert diag['source_clause_pair']==[7015,12862]
drow=diag['templates'][97]['parameters'][0];rho=mk('VAR','independent','row')
def abstract(j,row):
 contexts=[]
 @lru_cache(None)
 def go(i,env=()):
  z=ts[i]
  if z[0]=='NUM':assert i==F;return i
  if z[0]=='I':return I(go(z[1],env),go(z[2],env))
  if z[0]=='Q':return Q(ts[z[1]][1],go(z[2],(ts[z[1]][1],)+env))
  assert z[0]=='R';vs=[]
  for v in z[1:]:
   if ts[v][1]==row and row not in env:contexts.append(env);vs.append(rho)
   else:vs.append(v)
  return mk('R',*vs)
 out=go(j);assert contexts;return out,{x for e in contexts for x in e}
gold,oc=abstract(mf['Diagonal'],30);gnew,nc=abstract(bf['Diagonal'],30);assert oc=={5}and nc=={36}
for sc,goal in zip(diag['templates'][97:],(I(gold,gnew),I(gnew,gold))):
 assert sc['parameters']==[drow]and not sc['guards']and import_(diag,sc['output'],[(drow,rho)])==goal
 variable=[]
 for x,y in sc['disequalities']:
  if drow in(x,y):z=y if x==drow else x;assert diag['terms'][z][0]=='NUM';variable.append(diag['terms'][z][1])
  else:assert diag['terms'][x][0]==diag['terms'][y][0]=='NUM'and diag['terms'][x][1]!=diag['terms'][y][1]
 assert sorted(variable)==[5,36]and len(sc['disequalities'])==76
assert import_(diag,diag['instances']['30']['old'])==mf['Diagonal']and import_(diag,diag['instances']['30']['actual'])==bf['Diagonal']
def check_link(c):
 assert c['parent_pins']=={k:h for k,(p,h)in spec.items()}and c['source_pins']=={'full_x0':XP,'whole_witness':OP,'paid_outer_U':UP,'PT_intake':IP}
 assert c['actual_PT_P0_Gamma7']==[13164,13158,12862]and c['old_P0_Gamma7']==[7385,7015]and c['paid_old_PT']==1214 and c['whole_substitution']==[17,28]
 seen=[];unique=set()
 for j,t in enumerate(c['terms']):
  assert tuple(t)not in unique;unique.add(tuple(t))
  if t[0]=='NUM':assert len(t)==2 and type(t[1])is int and t[1]>=0;seen.append(mk(*t))
  else:assert t[0]in('R','E','I','Q')and len(t)==3 and all(type(k)is int and 0<=k<j for k in t[1:]);seen.append(mk(t[0],seen[t[1]],seen[t[2]]))
 def loc(j):assert type(j)is int and 0<=j<len(seen);return seen[j]
 assert {k:loc(v)for k,v in c['definitions'].items()}=={'OriginalOutputPTGamma7At28':A,'OuterMemberAlignedOldOutputGamma7':middle,'ActualOutputPTGamma7_12862':B}
 out=[];calls=[];gens=[]
 for j,r in enumerate(c['proof']):
  if r['rule']=='CALL':
   key=r['parent'];assert r['export']in set(parents[key]['roots'])|({'composition','distribution'}if key=='ops'else set());sc=verified[key][r['export']];args=[loc(v)for v in r['args']];assert len(args)==len(sc['parameters'])and not sc['guards'];binding=list(zip(sc['parameters'],args))
   for u,v in sc['disequalities']:
    uu,vv=ts[import_(parents[key],u,binding)],ts[import_(parents[key],v,binding)];assert uu[0]==vv[0]=='NUM'and uu[1]!=vv[1]
   expected=import_(parents[key],sc['output'],binding);calls.append((key,r['export'],args))
  elif r['rule']=='MP':
   a,b=r['args'];assert type(a)is type(b)is int and 0<=a<j and 0<=b<j;ante,expected=im(out[a]);assert ante==out[b]
  else:
   assert r['rule']=='GEN';v,p=r['args'];assert type(p)is int and 0<=p<j;v=loc(v);assert ts[v][0]=='NUM';expected=mk('Q',v,out[p]);gens.append((j,ts[v][1],p))
  assert loc(r['formula'])==expected;out.append(expected)
 assert len(out)==124 and c['endpoint']==123 and out[-1]==loc(c['output'])==I(A,B)
 return calls,gens
calls,gens=check_link(L);assert set(k for k,n,a in calls)==set(spec)
assert {ts[a[0]][1]for k,n,a in calls if k=='app'}=={28,32}
assert {ts[a[0]][1]for k,n,a in calls if k=='domains'}==set(range(30,36))
for k,n,a in calls:
 if k=='domains':assert ts[a[1]][1]==ts[a[0]][1]+1
assert sorted((n,ts[a[0]][1])for k,n,a in calls if k=='diagonal')==sorted((n,30)for n in diag['roots'])
assert sorted(v for _,v,_ in gens)==list(range(30,36))
for k,n,a in calls:
 if k=='domains':assert n==('domainProbe2ToFresh'if ts[a[0]][1]in(32,33)else'domainFreshToProbe2')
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
for mode in('wrong_pin','wrong_scope','wrong_paid_PT','wrong_substitution','reverse','HYP','SUBST','selfMP','GENforward','GENwrong','wrongWell','wrong_Gamma0','wrongApp','forbidden5','forbidden36'):
 c=copy.deepcopy(L)
 def numid(n):
  j=next((i for i,t in enumerate(c['terms'])if t==['NUM',n]),None)
  if j is None:j=len(c['terms']);c['terms'].append(['NUM',n])
  return j
 if mode=='wrong_pin':c['parent_pins']['app']='0'*64
 elif mode=='wrong_scope':c['actual_PT_P0_Gamma7']=[12236,12230,11556]
 elif mode=='wrong_paid_PT':c['paid_old_PT']=1163
 elif mode=='wrong_substitution':c['whole_substitution']=[17,26]
 elif mode=='reverse':c['output']=c['definitions']['OriginalOutputPTGamma7At28']
 elif mode in('HYP','SUBST'):c['proof'][0]['rule']=mode
 elif mode=='selfMP':j,r=next((j,r)for j,r in enumerate(c['proof'])if r['rule']=='MP');r['args'][0]=j
 elif mode=='GENforward':next(r for r in c['proof']if r['rule']=='GEN')['args'][1]=124
 elif mode=='GENwrong':next(r for r in c['proof']if r['rule']=='GEN')['args'][0]=numid(28)
 elif mode=='wrongWell':next(r for r in c['proof']if r.get('parent')=='well_param')['parent']='well_output'
 elif mode=='wrong_Gamma0':c['actual_PT_P0_Gamma7']=[13164,13158,12452]
 else:next(r for r in c['proof']if r.get('parent')=='app')['args'][0]=numid({'wrongApp':30,'forbidden5':5,'forbidden36':36}[mode])
 reject(c,'link_'+mode,check_link)
for si in(97,98):
 for value in(5,36):
  c=copy.deepcopy(diag);sc=c['templates'][si];i=next(i for i,(x,y)in enumerate(sc['disequalities'])if drow in(x,y)and any(c['terms'][z]==['NUM',value]for z in(x,y)));sc['disequalities'].pop(i)
  reject(c,'diagonal'+str(si)+'_missing_guard'+str(value),replay)
 c=copy.deepcopy(diag);c['templates'][si]['parameters']=[];reject(c,'diagonal'+str(si)+'_undeclared_parameter',replay)
for value in(5,36):
 c=copy.deepcopy(L);j=next((i for i,t in enumerate(c['terms'])if t==['NUM',value]),None)
 if j is None:j=len(c['terms']);c['terms'].append(['NUM',value])
 next(r for r in c['proof']if r.get('parent')=='diagonal')['args'][0]=j
 reject(c,'forbidden_diagonal_'+str(value),check_link)
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'INDEPENDENT_FORWARD_OUTPUT_PT_GAMMA7_PASS','checker_sha256':sha(Path(__file__)),'certificate_sha256':LP,'note_sha256':NP1,'parent_pins':{k:pin for k,(p,pin)in spec.items()},'native_parents':summary,'source_actual_PT_P0_Gamma7':[13164,13158,12862],'source_old_P0_Gamma7':[7385,7015],'paid_old_PT':1214,'whole_substitution':[17,28],'initial_capture_events':captures,'free_labels':[1,28],'matrix':'App(T,x,y) iff (App(R,x,y) AND App(A,y,y))','outer_rows':12956,'outer_guards':147,'link_rows':124,'GEN_rows':gens,'ordinary_App_rows':[28,32],'diagonal_row':30,'diagonal_members':[35,35],'symbolic_diagonal_guards':[5,36],'diagonal_capture_binders':{'old':[5],'new':[36]},'domain_rows':list(range(30,36)),'negative_controls':negative,'seconds':time.monotonic()-START,'scope':'Exact forward output-PT Gamma7 and new outer/diagonal source meanings. Every native parent replayed; no uniform coordinate-substitution rule, wholePT/U or kernel claim.'}
assert report['seconds']<25 and len(ts)<50000;out=OWN/'forward-pt-gamma7-independent-check.json';assert not out.exists();out.write_text(json.dumps(report,indent=2)+'\n',encoding='utf-8');print(json.dumps(report,indent=2));print('receipt_sha256',sha(out))
