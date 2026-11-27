"""Independent source, native-schema and linked-DAG audit of shallow C2 Gamma9."""
from pathlib import Path
from functools import lru_cache
from collections import Counter
from datetime import datetime,timezone
import ast,copy,json,hashlib,time
H=Path(__file__).resolve().parent
seed=H/'check-gamma0-shared-app-independent.py'
assert hashlib.sha256(seed.read_bytes()).hexdigest()=='1f7f211d29bdc9971e1f078cfb54e0f85a45f2db488cda7c979299d642bc8b38'
body=[]
for st in ast.parse(seed.read_text(encoding='utf-8-sig')).body:
 if isinstance(st,ast.Assign) and any(isinstance(t,ast.Name) and t.id=='a' for t in st.targets):break
 body.append(st)
exec(compile(ast.Module(body=body,type_ignores=[]),str(seed),'exec'),globals())
QDIR=W/'lanes/q-machine/viable-alternative'
LP='9d02070dde3bbf16740542346a4109fef28ea91c49d534a262d52de620fe4084'
L=load(E/'native-c2-gamma9-linked-certificate.json',LP)
SPECS={
 'outer':(E/'native-c2-gamma9-outer-alpha-certificate.json','c941136b20dfaeb6babaae15855720cd7c8554c269eb45e7107636c4af6a4da8'),
 'filter':(E/'native-c2-gamma9-filter-member-alpha-certificate.json','f513a9fa17330975f4a9c2d104fcc4418bd2e7a295cd72ee801c0ac75acce347'),
 'well_param':(E/'native-c2-shared-well26support27-v2-certificate.json','1bc77186dd6c655491d1b33eb90f9d4b963809fbbcfef419d21a8a2117f60597'),
 'well_output':(E/'native-c2-gamma2-output-well-certificate.json','6791463a9b0e6bf4d8bfa9c9b595ef95931ba7808e4ce8c978c443aea1fee6c7'),
 'well_second':(E/'native-c2-gamma2-second-param-well-certificate.json','f1464ef3192da8aac6bbfed69eb4f48566f28176e731b49c89a1e76f58d84a55'),
 'apps':(E/'native-c2-gamma2-shared-app-certificate.json','ebced80f458d0287c27727dde9c4b501e0ed9250d12f6c5794c30a694810660f'),
 'diagonal':(E/'native-c2-gamma8-inner-diag-app-certificate.json','eb3f6a846a38658b283ff23a04f695c6e31584f40d30c5594dcf561a529ef755'),
 'edge':(E/'native-c2-gamma9-inner-edge-app-certificate.json','27cb7337c33983697165377ac92a3602424026d790afe3136ec281237d138ea5'),
 'domains':(QDIR/'native-domain-probe-schema-certificate.json','c4fbb57fa9b71ffa67c8c3b942244719b98b399e94402b8232c924db84950089'),
 'ops':(E/'native-gamma0-congruence-operations-certificate.json','6c1a1f09e6352562dd4fe34e6fc47e26871080eda845e45d440a05826a753f8a')}
certs={a:load(*sp)for a,sp in SPECS.items()};maps={a:canon(c['terms'])for a,c in certs.items()};lm=canon(L['terms'])
R=lambda x,y:mk('R',num(x),num(y));iff=lambda a,b:And(i(a,b),i(b,a))
Nb=lambda z,x,y:And(q(z,iff(R(x,z),R(y,z))),q(z,iff(R(z,x),R(z,y))))
oldD=lambda x:q(2,i(R(1,2),R(x,2)))
actualD=lambda x:q(x+1,i(R(1,x+1),R(x,x+1)))
def clause(j,n):
 for _ in range(n):_,j=conj(j)
 return conj(j)[0]
oldg,newg=clause(op0,9),clause(np0,9)
assert oldg==om[7244] and newg==sm[11398]
def parts8(j,labels):
 ar,asu,br,bsu,tr,ts,x,y,z=labels
 da,j=allguard(j,ar);dsa,j=allguard(j,asu);wa,j=imp(j)
 dbb,j=allguard(j,br);dsb,j=allguard(j,bsu);wb,j=imp(j)
 dt,j=conj(exists(j,tr));dst,j=conj(exists(j,ts));wt,fil=conj(j)
 dx,j=allguard(fil,x);dy,matrix=allguard(j,y)
 lf,rf=conj(matrix);at,meet=imp(lf);assert imp(rf)==(meet,at)
 appR,tail=conj(meet);nb,inner=conj(tail);dz,apps=conj(exists(inner,z));aa,ab=conj(apps)
 return {'WellA':wa,'WellB':wb,'WellT':wt,'Filter':fil,'Matrix':matrix,'AppT':at,'AppR':appR,'Nb':nb,'Inner':inner,'InnerD':dz,'DiagA':aa,'EdgeB':ab,'domains':[da,dsa,dbb,dsb,dt,dst,dx,dy,dz]}
oparts=parts8(oldg,[12,21,3,14,22,23,6,7,30]);nparts=parts8(newg,[26,27,28,29,30,31,32,33,34])
fields=[('WellA',6540,9850),('WellB',6672,10037),('WellT',6563,10861),('Filter',7219,11373),('Matrix',7215,11369),('AppT',6569,10904),('AppR',6579,10913),('Nb',6771,11199),('Inner',7204,11358),('InnerD',7019,2089),('DiagA',7078,11208),('EdgeB',7195,11349)]
for key,a,b in fields:assert oparts[key]==om[a] and nparts[key]==sm[b]
assert oparts['domains']==[oldD(v)for v in (12,21,3,14,22,23,6,7,30)]
assert nparts['domains']==[actualD(v)for v in (26,27,28,29,30,31,32,33,34)]
assert oparts['Nb']==Nb(100,6,7) and nparts['Nb']==Nb(4096,32,33)
assert fv(oparts['DiagA'])=={1,12,30} and fv(oparts['EdgeB'])=={1,3,6,30}
assert fv(nparts['DiagA'])=={1,26,34} and fv(nparts['EdgeB'])=={1,28,32,34}
assert fv(oldg)=={1,17} and fv(newg)=={1,24}
# Capture-avoiding source substitution, independently defined; a binder whose
# body lacks the source variable is retained, even when it equals the target.
@lru_cache(None)
def labs(j):
 t=ct[j]
 if t[0]=='NUM':return frozenset()
 if t[0]=='R':return frozenset(ct[x][1]for x in t[1:])
 if t[0]=='I':return labs(t[1])|labs(t[2])
 assert t[0]=='Q';return labs(t[2])|{ct[t[1]][1]}
captures=[]
@lru_cache(None)
def safe(j,x,y):
 t=ct[j]
 if x==y or t[0]=='NUM':return j
 if t[0]=='R':return mk('R',*[num(y if ct[v][1]==x else ct[v][1])for v in t[1:]])
 if t[0]=='I':return i(safe(t[1],x,y),safe(t[2],x,y))
 assert t[0]=='Q';z=ct[t[1]][1];b=t[2]
 if z==x or x not in fv(b):return j
 if z!=y:return q(z,safe(b,x,y))
 fresh=1+max({x,y}|set(labs(b)));captures.append((x,y,z,fresh));return q(fresh,safe(safe(b,z,fresh),x,y))
old=safe(oldg,17,24)
def renamed(j,ren):
 changes=Counter()
 @lru_cache(None)
 def go(k):
  t=ct[k]
  if t[0]in('NUM','R'):return k
  if t[0]=='I':return i(go(t[1]),go(t[2]))
  assert t[0]=='Q';x=ct[t[1]][1];b=t[2];y=ren.get(x,x)
  if x!=y:assert y not in fv(b)-{x};changes[x]+=1;b=safe(b,x,y)
  return q(y,go(b))
 out=go(j);return out,changes
outermap={12:26,21:27,3:28,14:29,22:30,23:31}
middle,changes=renamed(old,outermap)
assert changes==Counter({x:1 for x in outermap}) and db(old)==db(middle)
midparts=parts8(middle,[26,27,28,29,30,31,6,7,30]);oldfilter=midparts['Filter']
assert 30 in fv(oldfilter) and 22 not in fv(oparts['Inner'])
# The free output row30 survives; the nested Ex30 still denotes its own z.
assert midparts['Inner']==safe(safe(oparts['Inner'],12,26),3,28)
assert 30 not in fv(midparts['Inner']) and 30 in fv(midparts['AppT'])
partial,mc=renamed(oldfilter,{6:32,7:33,30:34})
assert mc==Counter({6:1,7:1,30:1}) and db(oldfilter)==db(partial)
assert fv(oldfilter)==fv(partial)=={1,24,26,28,30}
assert db(old)==db(newg) and fv(old)==fv(middle)=={1,24}
expecteddefs={'OldAlignedGamma9':old,'OuterRenamedGamma9':middle,'ActualGamma9':newg,'OldAlignedFilter':oldfilter,'MembersRenamedGamma9Filter':partial,'ActualFilter':nparts['Filter']}
assert {k:lm[v]for k,v in L['definitions'].items()}==expecteddefs and lm[L['output']]==i(old,newg)
for alias in ('outer','filter','diagonal','edge'):
 c=certs[alias];assert c['templates'][:97]==P['templates'] and c['terms'][:len(P['terms'])]==P['terms'] and c['parent_certificate_sha256']==PP
for alias,defs,a,b,nrows,ng in [
 ('outer',{'OldAlignedP0Gamma9':old,'OuterRenamedGamma9':middle},old,middle,16860,183),
 ('filter',{'OldAlignedGamma9Filter':oldfilter,'MembersRenamedGamma9Filter':partial},oldfilter,partial,8200,69)]:
 c=certs[alias];m=maps[alias];sc=c['templates'][-1]
 assert {k:m[v]for k,v in c['definitions'].items()}==defs
 assert not sc['parameters'] and not sc['guards'] and m[sc['output']]==i(a,b)
 assert len(sc['proof'])==nrows and len(sc['disequalities'])==ng
 for x,y in sc['disequalities']:assert c['terms'][x][0]==c['terms'][y][0]=='NUM' and c['terms'][x][1]!=c['terms'][y][1]
# Inspect every new symbolic App row and retained CALL/R8 order witness.
# Noninjective diagonal coordinate collapse is NOT treated as an inference.
reconstructed={}
for alias,first,last,nscope in [('diagonal',34,34,'gamma8Innerdiag'),('edge',32,34,'gamma9Inneredge')]:
 dst=certs[alias];dm=maps[alias];perm={30:first,31:last,32:35,33:36,34:37,35:38,36:39}
 assert dst['reconstruction_numeric_map']=={str(k):v for k,v in perm.items()}
 assert dst['reconstructed_source_sha256']==CP
 @lru_cache(None)
 def trans(j):
  t=C['terms'][j]
  if t[0]=='NUM':return num(perm.get(t[1],t[1]))
  if t[0]=='VAR':return mk('VAR',nscope if t[1]=='gamma0App'else t[1],t[2])
  return mk(t[0],trans(t[1]),trans(t[2]))
 count=0
 for os,ds in zip(C['templates'][97:99],dst['templates'][97:]):
  assert [dm[x]for x in ds['parameters']]==[trans(x)for x in os['parameters']]
  for field in ('guards','disequalities'):assert [[dm[a],dm[b]]for a,b in ds[field]]==[[trans(a),trans(b)]for a,b in os[field]]
  assert dm[ds['output']]==trans(os['output']) and ds['endpoint']==os['endpoint'] and len(ds['proof'])==len(os['proof'])
  for r,t in zip(os['proof'],ds['proof']):
   assert r['rule']==t['rule'] and trans(r['formula'])==dm[t['formula']];rule=r['rule'];a,b=r['args'],t['args']
   if rule=='CALL':assert a[0]==b[0] and a[2]==b[2] and [trans(j)for j in a[1]]==[dm[j]for j in b[1]]
   elif rule=='MP':assert a==b
   elif rule=='GEN':assert trans(a[0])==dm[b[0]] and a[1]==b[1]
   elif rule=='R8':assert [trans(j)for j in a[:4]]==[dm[j]for j in b[:4]] and a[4]==b[4]
   else:assert [trans(j)for j in a]==[dm[j]for j in b]
   count+=1
 reconstructed[alias]=count
# Exact App endpoint argument order and universal row-interface guards.
def rowform(j,label,rv):
 contexts=[]
 @lru_cache(None)
 def go(k,ctx=()):
  t=ct[k]
  if t[0]=='NUM':assert t[1]==1;return k
  if t[0]=='I':return i(go(t[1],ctx),go(t[2],ctx))
  if t[0]=='Q':return mk('Q',t[1],go(t[2],(ct[t[1]][1],)+ctx))
  assert t[0]=='R';args=[]
  for v in t[1:]:
   if ct[v][1]==label and label not in ctx:contexts.append(ctx);args.append(rv)
   else:args.append(v)
  return mk('R',*args)
 out=go(j);assert contexts;return out,set(v for ctx in contexts for v in ctx)
for alias,key,orow,val,oi,ni,coords in [('diagonal','DiagA',12,26,7078,11208,[34,34]),('edge','EdgeB',3,28,7195,11349,[32,34])]:
 c=certs[alias];m=maps[alias];rp=c['definitions']['row_parameter'];rv=m[rp]
 a=safe(safe(oparts[key],orow,val),30,34);a=safe(a,6,32)if alias=='edge'else safe(a,7,33);b=nparts[key]
 assert db(a)==db(b)
 aa,ca=rowform(a,val,rv);bb,cb=rowform(b,val,rv);assert ca=={5} and cb=={35}
 assert c['definitions']['members']==coords
 for sc,la,lb in zip(c['templates'][97:],[aa,bb],[bb,aa]):
  assert sc['parameters']==[rp] and not sc['guards'] and m[sc['output']]==i(la,lb)
  variable=[]
  for x,y in sc['disequalities']:
   if rp in(x,y):v=y if x==rp else x;assert c['terms'][v][0]=='NUM';variable.append(c['terms'][v][1])
   else:assert c['terms'][x][0]==c['terms'][y][0]=='NUM' and c['terms'][x][1]!=c['terms'][y][1]
  assert sorted(variable)==[5,35]
 info=c['instances'][str(val)];assert (info['old_clause_app_term'],info['actual_clause_app_term'])==(oi,ni) and m[info['old']]==a and m[info['actual']]==b
# Both parameter guards are contravariant; the existential output is forward.
for alias,key,name,direction in [('well_param','WellA','actual9850ToOldWell26Support27',-1),('well_second','WellB','actual10037ToOldWell28Support29',-1),('well_output','WellT','oldWell30Support31ToActual10861',1)]:
 c=certs[alias];m=maps[alias];sc=next(s for s in c['templates']if s['name']==name)
 a,b=midparts[key],nparts[key];assert m[sc['output']]==(i(a,b)if direction==1 else i(b,a)) and db(a)==db(b)
# Strict native replay of every pinned parent. No R00 alias is admitted.
rp=H/'check-native-library-q218.py';RP='b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750';assert hashlib.sha256(rp.read_bytes()).hexdigest()==RP
body=[]
for st in ast.parse(rp.read_text()).body:
 if isinstance(st,ast.Assign)and isinstance(st.targets[0],ast.Tuple):break
 body.append(st)
env={'__file__':str(rp)};exec(compile(ast.Module(body=body,type_ignores=[]),str(rp),'exec'),env);replay=env['ns']['replay'];verified={}
for alias,c in certs.items():
 assert time.monotonic()-START<25
 assert not any(r['rule']=='CODE_ALIAS_R00'for s in c['templates']for r in s['proof'])
 verified[alias],_,_,_=replay(c)
extra={'composition','distribution','neighborhoodProbe100To4096','neighborhoodProbe4096To100'}
for name in extra:
 sc=verified['ops'][name];pp=[maps['ops'][x]for x in sc['parameters']];assert not sc['guards']
 if name=='composition':a,b,c=pp;ex=i(i(a,b),i(i(b,c),i(a,c)));assert not sc['disequalities']
 elif name=='distribution':a,b,z=pp;ex=i(mk('Q',z,i(a,b)),i(mk('Q',z,a),mk('Q',z,b)));assert not sc['disequalities']
 else:
  x,y=pp
  def symnb(z):
   z=num(z);return And(mk('Q',z,iff(mk('R',x,z),mk('R',y,z))),mk('Q',z,iff(mk('R',z,x),mk('R',z,y))))
  ex=i(symnb(100),symnb(4096))if name.endswith('100To4096')else i(symnb(4096),symnb(100))
 assert maps['ops'][sc['output']]==ex

def native(alias,name,args):
 c=certs[alias];assert name in set(c['roots'])|(extra if alias=='ops'else set());s=verified[alias][name]
 assert len(args)==len(s['parameters'])and not s['guards'];sub=dict(zip(s['parameters'],args))
 @lru_cache(None)
 def val(j):
  if j in sub:return sub[j]
  t=c['terms'][j]
  if t[0]=='NUM':return mk(*t)
  assert t[0]in('I','Q','R','E');return mk(t[0],val(t[1]),val(t[2]))
 for x,y in s['disequalities']:
  u,v=ct[val(x)],ct[val(y)];assert u[0]==v[0]=='NUM'and u[1]!=v[1]
 return val(s['output'])
def check(packet):
 assert packet['parent_pins']=={k:v[1]for k,v in SPECS.items()} and packet['full_x0_sha256']==SP and packet['whole_witness_sha256']==OP
 assert(packet['old_gamma9_source_term'],packet['actual_gamma9_source_term'])==(7244,11398)
 pm=canon(packet['terms']);assert{k:pm[v]for k,v in packet['definitions'].items()}==expecteddefs;out=[]
 for j,r in enumerate(packet['proof']):
  rule=r['rule'];args=r['args']
  if rule=='CALL':f=native(r['parent'],r['export'],[pm[a]for a in args])
  elif rule=='MP':
   assert len(args)==2 and all(type(k)is int and 0<=k<j for k in args);a,b=imp(out[args[0]]);assert a==out[args[1]];f=b
  else:
   assert rule=='GEN'and len(args)==2;z,k=args;assert type(k)is int and 0<=k<j and ct[pm[z]][0]=='NUM';f=mk('Q',pm[z],out[k])
  assert f==pm[r['formula']];out.append(f)
 assert packet['endpoint']==len(out)-1 and out[-1]==pm[packet['output']]==i(old,newg)
 return out
rows=check(L);assert len(rows)==224
appcalls=Counter((r['parent'],r['export'],tuple(L['terms'][a][1]for a in r['args']))for r in L['proof']if r['rule']=='CALL'and r['parent']in('apps','diagonal','edge'))
assert appcalls==Counter({('apps',name,(v,)):1 for name in certs['apps']['roots']for v in (24,30)}|{('diagonal',name,(26,)):1 for name in certs['diagonal']['roots']}|{('edge',name,(28,)):1 for name in certs['edge']['roots']})
gens=[(j,L['terms'][r['args'][0]][1])for j,r in enumerate(L['proof'])if r['rule']=='GEN'];assert set(z for _,z in gens)==set(range(26,35))
negative=[]
def reject(c,label,fn):
 assert time.monotonic()-START<25
 try:fn(c)
 except(AssertionError,KeyError,IndexError,TypeError,ValueError):negative.append(label)
 else:raise AssertionError(('corruption accepted',label))
def putter(ts):
 ix={tuple(t):j for j,t in enumerate(ts)}
 def term(*z):
  if z not in ix:ix[z]=len(ts);ts.append(list(z))
  return ix[z]
 @lru_cache(None)
 def put(j):
  t=ct[j];return term(*t)if t[0]in('NUM','VAR')else term(t[0],put(t[1]),put(t[2]))
 return term,put,ix
for alias in ('outer','filter'):
 for mode in ('guard','selfMP','GEN_forward','reverse'):
  c=copy.deepcopy(certs[alias]);s=c['templates'][-1];term,put,ix=putter(c['terms'])
  if mode=='guard':del s['disequalities'][len(s['disequalities'])//2]
  elif mode=='selfMP':j,r=next((j,r)for j,r in enumerate(s['proof'])if r['rule']=='MP');r['args'][0]=j
  elif mode=='GEN_forward':next(r for r in s['proof']if r['rule']=='GEN')['args'][1]=len(s['proof'])
  else:a,b=imp(maps[alias][s['output']]);s['output']=put(i(b,a));s['proof'][s['endpoint']]['formula']=s['output']
  reject(c,alias+'_'+mode,replay)
valid={}
for alias in ('diagonal','edge'):
 src=certs[alias];rp=src['definitions']['row_parameter'];valid[alias]=[]
 for idx in(97,98):
  for forbidden in(5,35):
   c=copy.deepcopy(src);s=c['templates'][idx];j=next(j for j,pair in enumerate(s['disequalities'])if rp in pair and any(c['terms'][x]==['NUM',forbidden]for x in pair));del s['disequalities'][j];reject(c,alias+str(idx)+'_missing_guard'+str(forbidden),replay)
 # Genuine numeric CALLs must reject forbidden rows without an impossible
 # reflexive disequality assumption; allowed cases are diagnostics only.
 for value in(0,1,26,28,34,5,35):
  c=copy.deepcopy(src);term,put,ix=putter(c['terms'])
  @lru_cache(None)
  def inst(j):
   if j==rp:return term('NUM',value)
   t=c['terms'][j];return j if t[0]in('NUM','VAR')else term(t[0],inst(t[1]),inst(t[2]))
  for ss in src['templates'][97:]:
   out=inst(ss['output']);guards=[[inst(a),inst(b)]for a,b in ss['disequalities']];guards=[g for g in guards if g[0]!=g[1]]
   c['templates'].append({'name':ss['name']+'Check'+str(value),'parameters':[],'guards':[],'disequalities':guards,'output':out,'proof':[{'rule':'CALL','args':[ss['name'],[term('NUM',value)],[]],'formula':out}],'endpoint':0})
  if value in(5,35):reject(c,alias+'_forbidden_CALL'+str(value),replay)
  else:done,_,_,_=replay(c);assert len(done)==101;valid[alias].append(value)
# Source-semantic corruptions, as actual changes of final proof formulas.
for mode in('wrong_inner_graph_order','capture_free_output30','leave_inner30','replace_Nb_by_true'):
 c=copy.deepcopy(certs['filter']);s=c['templates'][-1];term,put,ix=putter(c['terms'])
 if mode=='capture_free_output30':wrong=safe(partial,30,34)
 elif mode=='leave_inner30':wrong=renamed(oldfilter,{6:32,7:33})[0]
 else:
  dx,j=allguard(partial,32);dy,matrix=allguard(j,33);lr,rl=conj(matrix);at,meet=imp(lr);ar,tail=conj(meet);nb,inner=conj(tail);dz,ab=conj(exists(inner,34));aa,edge=conj(ab)
  if mode=='wrong_inner_graph_order':edge=safe(safe(safe(edge,32,50),34,32),50,34)
  else:nb=i(F,F)
  ex=neg(q(34,neg(And(dz,And(aa,edge)))));right=And(ar,And(nb,ex));wrong=q(32,i(dx,q(33,i(dy,iff(at,right)))))
 assert wrong!=partial
 s['output']=put(i(oldfilter,wrong));s['proof'][s['endpoint']]['formula']=s['output'];reject(c,mode,replay)
for mode in('wrong_parent','invented_rule','wrong_clause','reverse_output','drop_input','self_MP','GEN_forward','wrong_GEN_binder','wrong_first_Well','wrong_second_Well','wrong_output_Well','diag_row5','edge_row35','domain34_k34','reverse_probe','wrong_final_dependency'):
 c=copy.deepcopy(L);term,put,ix=putter(c['terms'])
 if mode=='wrong_parent':c['parent_pins']['filter']='0'*64
 elif mode=='invented_rule':c['proof'][0]['rule']='SUBST'
 elif mode=='wrong_clause':c['actual_gamma9_source_term']=11292
 elif mode=='reverse_output':c['output']=put(i(newg,old))
 elif mode=='drop_input':c['output']=put(newg)
 elif mode=='self_MP':j,r=next((j,r)for j,r in enumerate(c['proof'])if r['rule']=='MP');r['args'][0]=j
 elif mode=='GEN_forward':next(r for r in c['proof']if r['rule']=='GEN')['args'][1]=len(c['proof'])
 elif mode=='wrong_GEN_binder':next(r for r in c['proof']if r['rule']=='GEN')['args'][0]=term('NUM',30)
 elif mode.startswith('wrong_')and mode.endswith('_Well'):
  alias={'wrong_first_Well':'well_param','wrong_second_Well':'well_second','wrong_output_Well':'well_output'}[mode];r=next(r for r in c['proof']if r['rule']=='CALL'and r['parent']==alias);r['parent']='well_output'if alias!='well_output'else 'well_second'
 elif mode=='diag_row5':next(r for r in c['proof']if r['rule']=='CALL'and r['parent']=='diagonal')['args'][0]=term('NUM',5)
 elif mode=='edge_row35':next(r for r in c['proof']if r['rule']=='CALL'and r['parent']=='edge')['args'][0]=term('NUM',35)
 elif mode=='domain34_k34':next(r for r in c['proof']if r['rule']=='CALL'and r['parent']=='domains'and r['export']=='domainFreshToProbe2'and c['terms'][r['args'][0]]==['NUM',34])['args'][1]=term('NUM',34)
 elif mode=='reverse_probe':next(r for r in c['proof']if r['rule']=='CALL'and r['export']=='neighborhoodProbe100To4096')['export']='neighborhoodProbe4096To100'
 else:c['proof'][-1]['args'][1]=0
 reject(c,'link_'+mode,check)
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'INDEPENDENT_COMPLETE_GAMMA9_NATIVE_LINK_PASS','certificate_sha256':LP,'checker_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'reader_sha256':RP,'source_sha256':SP,'whole_witness_sha256':OP,'parent_pins':L['parent_pins'],'replayed_templates':{k:len(v)for k,v in verified.items()},'source_clause_positions':[7244,11398],'old_P_P0':[7415,7385],'actual_P_P0':[11490,11484],'source_fields':fields,'outer_binder_map':outermap,'member_inner_binder_map':{6:32,7:33,30:34},'free_output30_preserved':True,'inner_edge_order':'App(B,x,z)','adapted_independent_checker_sha256':'6099d2eb4cdc5ed6460cc266fc43a0b8e5476a9290c57813dc4e68a2d5f83286','reconstructed_compact_rows':reconstructed,'inner_App_capture_guards':[5,35],'inner_App_allowed_diagnostics':valid,'linked_rows':len(rows),'GEN_rows_labels':gens,'negative_controls':negative,'seconds':time.monotonic()-START,'scope':'Complete forward Gamma9 at locally aligned free row24, with exact diagonal/edge order, paid inner shadowing and all10 finite native parents. No outer P alpha/full P0/P/U/X0/Zero or kernel theorem.'}
assert report['seconds']<25
out=H/'gamma9-complete-linked-independent-check.json';assert not out.exists();out.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report))
