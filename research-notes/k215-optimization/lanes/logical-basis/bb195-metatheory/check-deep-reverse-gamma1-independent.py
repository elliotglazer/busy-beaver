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
QDIR=W/'lanes/q-machine/viable-alternative';LP='654684106889991d19706f164ae5f71ea183eb8efa7deae5964cbfe12d2b7643'
L=load(E/'native-u-ps-gamma1-reverse-linked-certificate.json',LP)
SPECS={
 'outer':(E/'native-u-ps-gamma1-outer-certificate.json','c51ac8ea882072822678831eb5eef991ea5e38330a78a87b3bbf7d8fd8f1e25f'),
 'well_output':(H/'native-u-ps-gamma6-well-certificate.json','5c4bbd2a8e7c55b26c1b4c21d6785bb4198c18f90d98c1014395bc94e76e586b'),
 'well_param':(E/'native-c2-gamma0-output-well-certificate.json','ef43807b65295cf67e65130609649a3f70fb3e06dc7a960292235e5272ff0963'),
 'app':(E/'native-c2-gamma2-shared-app-certificate.json','ebced80f458d0287c27727dde9c4b501e0ed9250d12f6c5794c30a694810660f'),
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
oldg,newg=og[1],ng[1];assert(oldg,newg)==(om[6649],sm[11556])and newg!=tg[1]
full=safe(op0,17,26);_,j=conj(full);old=conj(j)[0]
assert old==safe(oldg,17,26)and fv(old)==fv(newg)=={1,26}
oparts=filterparts(oldg,[12,21,22,23,6,7]);nparts=filterparts(newg,[28,29,30,31,32,33])
assert oparts['AppA']==om[6586]==neg(om[6585])
actualExcluded=imp(nparts['AppA'])[0];assert imp(nparts['AppA'])[1]==F
assert fv(actualExcluded)=={1,28,32,33}
assert oparts['Filter']==om[6629]and oparts['WellA']==om[6540]and oparts['WellT']==om[6563]
assert nparts['WellA']==sm[10037]and nparts['WellT']==sm[10861]
ren={12:28,21:29,22:30,23:31};outerAligned,changes=renamed(old,ren)
assert changes==Counter({x:1 for x in ren})
op=filterparts(outerAligned,[28,29,30,31,6,7]);oldFilter=op['Filter']
newFilter,memberChanges=renamed(oldFilter,{6:32,7:33});assert memberChanges==Counter({6:1,7:1})
@lru_cache(None)
def replaceFilter(j):
 if j==oldFilter:return newFilter
 t=ct[j]
 if t[0]in('NUM','R'):return j
 if t[0]=='I':return i(replaceFilter(t[1]),replaceFilter(t[2]))
 assert t[0]=='Q';return mk('Q',t[1],replaceFilter(t[2]))
middle=replaceFilter(outerAligned);mparts=filterparts(middle,[28,29,30,31,32,33])
assert mparts['Filter']==newFilter and mparts['WellA']==op['WellA']and mparts['WellT']==op['WellT']
assert db(old)==db(middle)==db(newg)and fv(middle)=={1,26}
assert mparts['AppA']==neg(imp(mparts['AppA'])[0])
expecteddefs={'ActualGamma1':newg,'AllOuterMemberAlignedOldGamma1':middle,'OriginalOldGamma1At26':old}
assert{k:lm[v]for k,v in L['definitions'].items()}==expecteddefs and lm[L['output']]==i(newg,old)
c=certs['outer'];m=maps['outer'];sc=c['templates'][-1]
assert len(c['templates'])==98 and c['templates'][:97]==P['templates']and c['terms'][:len(P['terms'])]==P['terms']and c['parent_certificate_sha256']==PP
assert{k:m[v]for k,v in c['definitions'].items()}=={'OriginalOldGamma1At26':old,'AllOuterMemberAlignedOldGamma1':middle}
assert not sc['parameters']and not sc['guards']and m[sc['output']]==i(middle,old)
assert len(sc['proof'])==11364 and len(sc['disequalities'])==147
for x,y in sc['disequalities']:assert c['terms'][x][0]==c['terms'][y][0]=='NUM'and c['terms'][x][1]!=c['terms'][y][1]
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
 assert packet['parent_pins']=={k:v[1]for k,v in SPECS.items()}
 assert packet['actual_PS_P0_Gamma1']==[12236,12230,11556]and packet['old_P_P0_Gamma1']==[7436,7385,6649]
 pm=canon(packet['terms']);assert{k:pm[v]for k,v in packet['definitions'].items()}==expecteddefs;out=[]
 for j,r in enumerate(packet['proof']):
  rule=r['rule'];args=r['args']
  if rule=='CALL':f=native(r['parent'],r['export'],[pm[a]for a in args])
  elif rule=='MP':
   assert len(args)==2 and all(type(k)is int and 0<=k<j for k in args);a,b=imp(out[args[0]]);assert a==out[args[1]];f=b
  else:
   assert rule=='GEN'and len(args)==2;z,k=args;assert type(k)is int and 0<=k<j and ct[pm[z]][0]=='NUM';f=mk('Q',pm[z],out[k])
  assert f==pm[r['formula']];out.append(f)
 assert packet['endpoint']==len(out)-1 and out[-1]==pm[packet['output']]==i(newg,old)
 return out
rows=check(L);assert len(rows)==130
# Exact actual calls and negative-App polarity. Each export is actually checked
# against the decoded clause; there is no generic free-coordinate substitution.
apps=Counter()
for r in L['proof']:
 if r['rule']=='CALL'and r['parent']=='app':
  z=L['terms'][r['args'][0]];assert z[0]=='NUM';apps[r['export'],z[1]]+=1
for value,key in((26,'AppR'),(28,'AppA'),(30,'AppT')):
 a,b=mparts[key],nparts[key]
 if key=='AppA':a,b=imp(a)[0],imp(b)[0]
 assert native('app','gamma2AppRowToCanonical',[num(value)])==i(a,b)
 assert native('app','gamma2CanonicalAppToRow',[num(value)])==i(b,a)
assert apps==Counter({(name,z):1 for name in ('gamma2AppRowToCanonical','gamma2CanonicalAppToRow')for z in (26,28,30)})
# Both directions of negation occur inside the iff. Inspect their exact
# derivations and the corresponding contravariant congruence calls.
negOld,negNew=mparts['AppA'],nparts['AppA'];a,b=imp(negOld)[0],imp(negNew)[0]
assert i(negNew,negOld)in rows and i(negOld,negNew)in rows
negCalls=[]
for k,r in enumerate(L['proof']):
 if r['rule']=='CALL'and r['parent']=='ops'and r['export']=='gamma0ImplicationCongruence':
  args=[lm[x]for x in r['args']]
  if args in ([b,a,F,F],[a,b,F,F]):negCalls.append(k)
assert len(negCalls)==2
assert native('well_param','oldWell28Support29ToActual10037',[])==i(mparts['WellA'],nparts['WellA'])
assert native('well_output','actual10861ToOldWell30Support31',[])==i(nparts['WellT'],mparts['WellT'])
negative=[]
def reject(c,label,fn):
 assert time.monotonic()-START<25
 try:fn(c)
 except(AssertionError,KeyError,IndexError,TypeError,ValueError):negative.append(label)
 else:raise AssertionError(('corruption accepted',label))
for mode in('missing_first_guard','missing_middle_guard','missing_last_guard','selfMP','GEN_forward','ALPHA','reverse'):
 c=copy.deepcopy(certs['outer']);s=c['templates'][-1];term,put,ix=putter(c['terms'])
 if mode.startswith('missing_'):del s['disequalities'][{'missing_first_guard':0,'missing_middle_guard':73,'missing_last_guard':146}[mode]]
 elif mode=='selfMP':j,r=next((j,r)for j,r in enumerate(s['proof'])if r['rule']=='MP');r['args'][0]=j
 elif mode=='GEN_forward':next(r for r in s['proof']if r['rule']=='GEN')['args'][1]=len(s['proof'])
 elif mode=='ALPHA':s['proof'][0]['rule']='ALPHA'
 else:s['output']=put(i(old,middle));s['proof'][s['endpoint']]['formula']=s['output']
 reject(c,'outer_'+mode,replay)
for mode in('wrong_parent','HYP','SUBST','wrong_clause','shallow_clause','output_PT','positive_Gamma0','reverse_output','drop_input','self_MP','GEN_forward','wrong_GEN','app_row5','app_row34','reverse_excluded_App','wrong_excluded_row','wrong_Well','wrong_final_dependency','unpaid_member_scope'):
 c=copy.deepcopy(L);term,put,ix=putter(c['terms'])
 if mode=='wrong_parent':c['parent_pins']['app']='0'*64
 elif mode in('HYP','SUBST'):c['proof'][0]['rule']=mode
 elif mode=='wrong_clause':c['actual_PS_P0_Gamma1'][2]=11524
 elif mode in('shallow_clause','output_PT','positive_Gamma0','reverse_output','drop_input'):
  dest={'shallow_clause':i(sm[10799],old),'output_PT':i(tg[1],old),'positive_Gamma0':i(ng[0],old),'reverse_output':i(old,newg),'drop_input':old}[mode]
  c['output']=put(dest);c['proof'][-1]['formula']=c['output']
 elif mode=='self_MP':j,r=next((j,r)for j,r in enumerate(c['proof'])if r['rule']=='MP');r['args'][0]=j
 elif mode=='GEN_forward':next(r for r in c['proof']if r['rule']=='GEN')['args'][1]=len(c['proof'])
 elif mode=='wrong_GEN':next(r for r in c['proof']if r['rule']=='GEN')['args'][0]=term('NUM',26)
 elif mode in('app_row5','app_row34'):next(r for r in c['proof']if r['rule']=='CALL'and r['parent']=='app')['args'][0]=term('NUM',5 if mode=='app_row5'else 34)
 elif mode in('reverse_excluded_App','wrong_excluded_row'):
  r=next(r for r in c['proof']if r['rule']=='CALL'and r['parent']=='app'and c['terms'][r['args'][0]]==['NUM',28])
  if mode=='wrong_excluded_row':r['args'][0]=term('NUM',26)
  else:r['export']='gamma2CanonicalAppToRow'if r['export']=='gamma2AppRowToCanonical'else 'gamma2AppRowToCanonical'
 elif mode=='wrong_Well':next(r for r in c['proof']if r['rule']=='CALL'and r['parent']=='well_param')['parent']='well_output'
 elif mode=='unpaid_member_scope':c['definitions']['AllOuterMemberAlignedOldGamma1']=put(outerAligned)
 else:c['proof'][-1]['args'][1]=0
 reject(c,'link_'+mode,check)
# Mutating exact derived negation endpoints cannot be hidden by metadata.
for mode in('positive_matrix','wrong_negation_variance'):
 c=copy.deepcopy(L);term,put,ix=putter(c['terms'])
 if mode=='positive_matrix':
  row=next(r for r in c['proof']if lm[r['formula']]==i(negNew,negOld));row['formula']=put(i(negNew,a))
 else:
  row=c['proof'][negCalls[0]];row['args'][0],row['args'][1]=row['args'][1],row['args'][0]
 reject(c,mode,check)
fields={key:{'old':next(k for k,v in enumerate(om)if v==oparts[key]),'actual':next(k for k,v in enumerate(sm)if v==nparts[key])}for key in oparts}
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'INDEPENDENT_DEEP_REVERSE_GAMMA1_PASS','certificate_sha256':LP,'checker_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'reader_sha256':RP,'source_sha256':SP,'old_witness_sha256':OP,'parent_pins':L['parent_pins'],'actual_PS_P0_Gamma1':[12236,12230,11556],'old_P_P0_Gamma1':[7436,7385,6649],'exact_clause_fields':fields,'outer_binder_map':ren,'member_binder_map':{6:32,7:33},'alpha_rows_guards':[11364,147],'replayed_parent_templates':{a:len(v)for a,v in verified.items()},'linked_rows':len(rows),'negation_congruence_rows':negCalls,'app_calls':[list(k)+[v]for k,v in apps.items()],'negative_controls':negative,'seconds':time.monotonic()-START,'scope':'Exact deep reverse exclusion clause only. Whole substituted P0 intake; paid alpha; strict all-six-parent replay and 130 closed link rows. Existing independently reviewed shared suppliers retained; no full P/U, X0, interpretation or kernel conclusion.'}
assert report['seconds']<25
out=H/'deep-reverse-gamma1-independent-check.json';assert not out.exists();out.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report))
