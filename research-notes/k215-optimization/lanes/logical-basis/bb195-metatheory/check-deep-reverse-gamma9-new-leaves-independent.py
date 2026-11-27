"""Independent audit of new deep reverse Gamma9 leaves/link; shared authored leaves require separate review."""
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
QDIR=W/'lanes/q-machine/viable-alternative';LP='fdb86c396aad42bc49cedb52a782be068c7d77029b17615a907d6380eb4d78f4'
L=load(QDIR/'native-u-ps-gamma9-reverse-linked-certificate.json',LP)
SPECS={
 'outer':(QDIR/'native-u-ps-gamma9-outer-certificate.json','800ce32bee6b115b9f5e9e857b8126a7267b33e7f0065de0603a43af267e5a07'),
 'filter':(QDIR/'native-u-ps-gamma9-filter-certificate.json','a0905db3d42067951c7a9ddb53e9b2441d5d0a863c754c3e8a889567a197f1f4'),
 'edge':(QDIR/'native-u-ps-gamma9-edge-certificate.json','712a78ba33f327d325ef0dcc1e99dfb1a596d7af815ff3166a5c2cbb0f1ac46b'),
 'diagonal':(H/'native-u-ps-gamma8-diagonal-certificate.json','32300374437119a7ea33385b1036ba32880ecd21ca64b72933ea2d70e9ba4ca1'),
 'app':(H/'native-u-ps-gamma8-app-certificate.json','bc99caf62ab30c9f0c0f45ed7eed14cc7600c3c1019342adf88f3d261cc7cb6d'),
 'well_output':(H/'native-u-ps-gamma8-well-certificate.json','15f9220440bb25a63bab2848a8e8759202ece59d9c9248b55f3e447ab8ab2788'),
 'well_param':(E/'native-c2-gamma0-output-well-certificate.json','ef43807b65295cf67e65130609649a3f70fb3e06dc7a960292235e5272ff0963'),
 'well_second':(E/'native-c2-gamma2-output-well-certificate.json','6791463a9b0e6bf4d8bfa9c9b595ef95931ba7808e4ce8c978c443aea1fee6c7'),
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
oldg,newg=og[9],ng[9];assert(oldg,newg)==(om[7244],sm[12144])and newg!=tg[9]
# Reuse independently authored syntax functions, not any producer setup.
f=H/'check-u-ps-gamma4-reverse-independent.py';assert hashlib.sha256(f.read_bytes()).hexdigest()=='1678154e71487a318452155e7aa117d89ad5be90d85845a55143323a575bc095'
captures=[]
exec(compile(ast.Module(body=[n for n in ast.parse(f.read_text(encoding='utf-8-sig')).body if isinstance(n,ast.FunctionDef)and n.name in('labs','safe')],type_ignores=[]),str(f),'exec'))
a=H/'check-gamma9-complete-linked-independent.py';assert hashlib.sha256(a.read_bytes()).hexdigest()=='fc920d0e5fb39c5bd2d5c3f16489ca95813e8db43d27dc03e07211d739382198'
exec(compile(ast.Module(body=[n for n in ast.parse(a.read_text(encoding='utf-8-sig')).body if isinstance(n,ast.FunctionDef)and n.name in('parts8','renamed','rowform','putter')],type_ignores=[]),str(a),'exec'))
R=lambda x,y:mk('R',num(x),num(y));iff=lambda a,b:And(i(a,b),i(b,a));Nb=lambda z,x,y:And(q(z,iff(R(x,z),R(y,z))),q(z,iff(R(z,x),R(z,y))))
oldD=lambda x:q(2,i(R(1,2),R(x,2)));actualD=lambda x:q(x+1,i(R(1,x+1),R(x,x+1)))
full=safe(op0,17,26);j=full
for _ in range(9):_,j=conj(j)
old=conj(j)[0];assert old==safe(oldg,17,26)and fv(old)==fv(newg)=={1,26}
oparts=parts8(oldg,[12,21,3,14,22,23,6,7,30]);nparts=parts8(newg,[28,29,30,31,32,33,34,35,36])
fields=[('WellA',6540,10037),('WellB',6672,10861),('WellT',6563,11618),('Filter',7219,12119),('Matrix',7215,12115),('AppT',6569,11661),('AppR',6579,11670),('Nb',6771,11945),('Inner',7204,12104),('InnerD',7019,3089),('DiagA',7078,11954),('EdgeB',7195,12095)]
for key,oi,ni in fields:assert oparts[key]==om[oi]and nparts[key]==sm[ni]
assert oparts['domains']==[oldD(v)for v in(12,21,3,14,22,23,6,7,30)]
assert nparts['domains']==[actualD(v)for v in range(28,37)]
assert oparts['Nb']==Nb(100,6,7)and nparts['Nb']==Nb(4096,34,35)
assert fv(oparts['EdgeB'])=={1,3,6,30}and fv(nparts['EdgeB'])=={1,30,34,36}
assert oparts['EdgeB']==safe(safe(om[6585],12,3),7,30)
ren={12:28,21:29,3:30,14:31,22:32,23:33};middle,changes=renamed(old,ren);assert changes==Counter({x:1 for x in ren})
midparts=parts8(middle,[28,29,30,31,32,33,6,7,101]);oldfilter=midparts['Filter']
assert(3,30,30,101)in captures and fv(midparts['EdgeB'])=={1,30,6,101}
partial,mc=renamed(oldfilter,{6:34,7:35,101:36});assert mc==Counter({6:1,7:1,101:1})
assert fv(oldfilter)==fv(partial)=={1,26,28,30,32}and db(oldfilter)==db(partial)
assert db(old)==db(middle)==db(newg)
expecteddefs={'ActualGamma9':newg,'OuterAlignedOldGamma9':middle,'OuterAlignedFilter':oldfilter,'MembersInnerAlignedFilter':partial,'ActualFilter':nparts['Filter'],'OriginalOldGamma9At26':old}
assert {k:lm[v]for k,v in L['definitions'].items()}==expecteddefs and lm[L['output']]==i(newg,old)
for alias in('outer','filter','edge'):
 c=certs[alias];assert c['templates'][:97]==P['templates']and c['terms'][:len(P['terms'])]==P['terms']and c['parent_certificate_sha256']==PP
for alias,defs,left,right,nrows,nguards in[
 ('outer',{'OriginalOldGamma9At26':old,'OuterAlignedOldGamma9':middle},middle,old,17965,183),
 ('filter',{'OuterAlignedOldGamma9Filter':oldfilter,'MembersInnerAlignedOldGamma9Filter':partial},partial,oldfilter,8200,73)]:
 c=certs[alias];m=maps[alias];sc=c['templates'][-1];assert {k:m[v]for k,v in c['definitions'].items()}==defs
 assert not sc['parameters']and not sc['guards']and m[sc['output']]==i(left,right)and len(sc['proof'])==nrows and len(sc['disequalities'])==nguards
 for x,y in sc['disequalities']:assert c['terms'][x][0]==c['terms'][y][0]=='NUM'and c['terms'][x][1]!=c['terms'][y][1]
# Independently reconstruct every NEW edge proof row, retaining rule metadata.
dst=certs['edge'];dm=maps['edge'];perm={30:34,31:36,32:37,33:38,34:39,35:40,36:41}
assert dst['reconstruction_map']=={str(k):v for k,v in perm.items()}and dst['source_certificate_sha256']==CP
@lru_cache(None)
def trans(j):
 t=C['terms'][j]
 if t[0]=='NUM':return num(perm.get(t[1],t[1]))
 if t[0]=='VAR':return mk('VAR','uPSGamma9edge',t[2])
 return mk(t[0],trans(t[1]),trans(t[2]))
reconstructed=0
for os,ds in zip(C['templates'][97:99],dst['templates'][97:]):
 assert [dm[j]for j in ds['parameters']]==[trans(j)for j in os['parameters']]
 for field in('guards','disequalities'):assert [[dm[x],dm[y]]for x,y in ds[field]]==[[trans(x),trans(y)]for x,y in os[field]]
 assert dm[ds['output']]==trans(os['output'])and ds['endpoint']==os['endpoint']and len(ds['proof'])==len(os['proof'])
 for r,t in zip(os['proof'],ds['proof']):
  assert r['rule']==t['rule']and trans(r['formula'])==dm[t['formula']];rule=r['rule'];a,b=r['args'],t['args']
  if rule=='CALL':assert a[0]==b[0]and a[2]==b[2]and [trans(j)for j in a[1]]==[dm[j]for j in b[1]]
  elif rule=='MP':assert a==b
  elif rule=='GEN':assert trans(a[0])==dm[b[0]]and a[1]==b[1]
  elif rule=='R8':assert [trans(j)for j in a[:4]]==[dm[j]for j in b[:4]]and a[4]==b[4]
  else:assert [trans(j)for j in a]==[dm[j]for j in b]
  reconstructed+=1
row=dst['definitions']['row_parameter'];rv=dm[row];a=safe(safe(midparts['EdgeB'],6,34),101,36);b=nparts['EdgeB'];aa,ca=rowform(a,30,rv);bb,cb=rowform(b,30,rv)
assert ca=={5}and cb=={37}and dst['definitions']['members']==[34,36]and db(a)==db(b)
for sc,left,right in zip(dst['templates'][97:],[aa,bb],[bb,aa]):
 assert sc['parameters']==[row]and not sc['guards']and dm[sc['output']]==i(left,right)
 variable=[]
 for x,y in sc['disequalities']:
  if row in(x,y):v=y if x==row else x;assert dst['terms'][v][0]=='NUM';variable.append(dst['terms'][v][1])
  else:assert dst['terms'][x][0]==dst['terms'][y][0]=='NUM'and dst['terms'][x][1]!=dst['terms'][y][1]
 assert sorted(variable)==[5,37]
info=dst['instances']['30'];assert (info['old_clause_term'],info['actual_clause_term'])==(7195,12095)and dm[info['old']]==a and dm[info['actual']]==b
# Every finite parent is replayed. This is NOT an independent source audit of
# the app/diagonal/reverseWell artifacts authored by this reviewer.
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
 assert packet['actual_PS_P0_Gamma9']==[12236,12230,12144]and packet['old_P_P0_Gamma9']==[7436,7385,7244]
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
rows=check(L);assert len(rows)==224
# Concrete consumption interfaces, not a new independent review of own leaves.
for alias,key,name in [('well_param','WellA','oldWell28Support29ToActual10037'),('well_second','WellB','oldWell30Support31ToActual10861'),('well_output','WellT','actual11618ToOldWell32Support33')]:
 expect=i(nparts[key],midparts[key])if alias=='well_output'else i(midparts[key],nparts[key]);assert native(alias,name,[])==expect
negative=[]
def reject(c,label,fn):
 assert time.monotonic()-START<25
 try:fn(c)
 except(AssertionError,KeyError,IndexError,TypeError,ValueError):negative.append(label)
 else:raise AssertionError(('corruption accepted',label))
for alias in('outer','filter'):
 for mode in('missing_guard','selfMP','GEN_forward','reverse'):
  c=copy.deepcopy(certs[alias]);s=c['templates'][-1];term,put,ix=putter(c['terms'])
  if mode=='missing_guard':del s['disequalities'][len(s['disequalities'])//2]
  elif mode=='selfMP':j,r=next((j,r)for j,r in enumerate(s['proof'])if r['rule']=='MP');r['args'][0]=j
  elif mode=='GEN_forward':next(r for r in s['proof']if r['rule']=='GEN')['args'][1]=len(s['proof'])
  else:a,b=imp(maps[alias][s['output']]);s['output']=put(i(b,a));s['proof'][s['endpoint']]['formula']=s['output']
  reject(c,alias+'_'+mode,replay)
for idx in(97,98):
 for forbidden in(5,37):
  c=copy.deepcopy(dst);s=c['templates'][idx];j=next(j for j,p in enumerate(s['disequalities'])if row in p and any(c['terms'][x]==['NUM',forbidden]for x in p));del s['disequalities'][j];reject(c,'edge'+str(idx)+'_missing_guard'+str(forbidden),replay)
valid=[]
for value in(0,1,28,30,36,5,37):
 c=copy.deepcopy(dst);term,put,ix=putter(c['terms'])
 @lru_cache(None)
 def inst(j):
  if j==row:return term('NUM',value)
  t=c['terms'][j];return j if t[0]in('NUM','VAR')else term(t[0],inst(t[1]),inst(t[2]))
 for s in dst['templates'][97:]:
  out=inst(s['output']);guards=[[inst(x),inst(y)]for x,y in s['disequalities']];guards=[p for p in guards if p[0]!=p[1]]
  c['templates'].append({'name':s['name']+'Check'+str(value),'parameters':[],'guards':[],'disequalities':guards,'output':out,'proof':[{'rule':'CALL','args':[s['name'],[term('NUM',value)],[]],'formula':out}],'endpoint':0})
 if value in(5,37):reject(c,'edge_forbidden_CALL'+str(value),replay)
 else:d,_,_,_=replay(c);assert len(d)==101;valid.append(value)
for mode in('wrong_parent','HYP','SUBST','wrong_clause','shallow_clause','output_PT','reverse_output','drop_input','self_MP','GEN_forward','wrong_GEN','edge_row5','edge_row37','reverse_edge','wrong_Well','missing_filter','wrong_final_dependency'):
 c=copy.deepcopy(L);term,put,ix=putter(c['terms'])
 if mode=='wrong_parent':c['parent_pins']['edge']='0'*64
 elif mode in('HYP','SUBST'):c['proof'][0]['rule']=mode
 elif mode=='wrong_clause':c['actual_PS_P0_Gamma9'][2]=12038
 elif mode=='shallow_clause':c['output']=put(i(sm[11398],old));c['proof'][-1]['formula']=c['output']
 elif mode=='output_PT':c['output']=put(i(tg[9],old));c['proof'][-1]['formula']=c['output']
 elif mode=='reverse_output':c['output']=put(i(old,newg));c['proof'][-1]['formula']=c['output']
 elif mode=='drop_input':c['output']=put(old)
 elif mode=='self_MP':j,r=next((j,r)for j,r in enumerate(c['proof'])if r['rule']=='MP');r['args'][0]=j
 elif mode=='GEN_forward':next(r for r in c['proof']if r['rule']=='GEN')['args'][1]=len(c['proof'])
 elif mode=='wrong_GEN':next(r for r in c['proof']if r['rule']=='GEN')['args'][0]=term('NUM',26)
 elif mode in('edge_row5','edge_row37'):next(r for r in c['proof']if r['rule']=='CALL'and r['parent']=='edge')['args'][0]=term('NUM',5 if mode=='edge_row5'else 37)
 elif mode=='reverse_edge':
  r=next(r for r in c['proof']if r['rule']=='CALL'and r['parent']=='edge');names=dst['roots'];r['export']=names[1]if r['export']==names[0]else names[0]
 elif mode=='wrong_Well':next(r for r in c['proof']if r['rule']=='CALL'and r['parent']=='well_second')['parent']='well_output'
 elif mode=='missing_filter':next(r for r in c['proof']if r['rule']=='CALL'and r['parent']=='filter')['export']='unpaidAlpha'
 else:c['proof'][-1]['args'][1]=0
 reject(c,'link_'+mode,check)
# Semantic mutations change actual native formulas in the new alpha child.
for mode in('unpaid_inner101','captured_B30','wrong_edge_z_x'):
 c=copy.deepcopy(certs['filter']);sc=c['templates'][-1];term,put,ix=putter(c['terms'])
 if mode=='unpaid_inner101':wrong=renamed(oldfilter,{6:34,7:35})[0]
 elif mode=='captured_B30':wrong=safe(partial,30,36)
 else:
  dx,j=allguard(partial,34);dy,mat=allguard(j,35);fw,_=conj(mat);at,meet=imp(fw);ar,tail=conj(meet);nb,inner=conj(tail);dz,ab=conj(exists(inner,36));da,eb=conj(ab);eb=safe(safe(safe(eb,34,50),36,34),50,36);inn=neg(q(36,neg(And(dz,And(da,eb)))));right=And(ar,And(nb,inn));wrong=q(34,i(dx,q(35,i(dy,iff(at,right)))))
 assert wrong!=partial;sc['output']=put(i(wrong,oldfilter));sc['proof'][sc['endpoint']]['formula']=sc['output'];reject(c,mode,replay)
shared={a:SPECS[a][1]for a in('app','diagonal','well_output')}
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'INDEPENDENT_NEW_GAMMA9_LEAVES_AND_LINK_PASS_SHARED_REVIEW_REQUIRED','certificate_sha256':LP,'checker_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'reader_sha256':RP,'source_sha256':SP,'old_witness_sha256':OP,'parent_pins':L['parent_pins'],'source_PS_P0_Gamma':[12236,12230,12144],'old_P_P0_Gamma':[7436,7385,7244],'source_fields':fields,'outer_map':ren,'capture_events':captures,'member_inner_map':{6:34,7:35,101:36},'new_edge_reconstructed_compact_rows':reconstructed,'new_edge_variable_guards':[5,37],'edge_allowed_CALLs':valid,'replayed_parent_templates':{a:len(v)for a,v in verified.items()},'linked_rows':len(rows),'negative_controls':negative,'shared_authored_dependencies_requiring_distinct_independent_review':shared,'seconds':time.monotonic()-START,'scope':'Independent source/native acceptance of machine worker new outer/filter/edge and exact224-row reverseGamma9 link. Shared app/diagonal/reverseWell are fully replayed but authored by this reviewer, so their independent source acceptance is explicitly delegated and required. No fullP/U/kernel claim.'}
assert report['seconds']<25
out=H/'deep-reverse-gamma9-new-leaves-independent-check.json';assert not out.exists();out.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report))
