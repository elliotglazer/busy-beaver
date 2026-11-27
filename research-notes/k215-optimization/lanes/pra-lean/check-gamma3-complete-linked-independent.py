"""Independent source, native-child and linked-DAG audit of full C2 Gamma3, independently recovered intersection."""
from pathlib import Path
from functools import lru_cache
from collections import Counter
from datetime import datetime,timezone
import ast,copy,json,hashlib,time
REVIEW=Path(__file__).resolve()
H=REVIEW.parents[1]/'logical-basis/bb195-metatheory'
seed=H/'check-gamma0-shared-app-independent.py'
assert hashlib.sha256(seed.read_bytes()).hexdigest()=='1f7f211d29bdc9971e1f078cfb54e0f85a45f2db488cda7c979299d642bc8b38'
# Only the accepted source decoding prefix; no producer or old tests execute.
body=[]
for st in ast.parse(seed.read_text(encoding='utf-8-sig')).body:
 if isinstance(st,ast.Assign) and any(isinstance(t,ast.Name) and t.id=='a' for t in st.targets):break
 body.append(st)
saved_file=__file__;__file__=str(seed)
exec(compile(ast.Module(body=body,type_ignores=[]),str(seed),'exec'),globals())
__file__=saved_file
ADAPTED_FROM='24d02f89971b80af6663729fee3aad1fe68b39cc707800af16488e7c8b9d4595'
HANDOFF='8ba2257cc889463ba84d499d03523c2db15100809e5d5fc4967468292ab9bdc7'
assert hashlib.sha256((E/'native-c2-gamma3-linked-proof.txt').read_bytes()).hexdigest()==HANDOFF

QDIR=W/'lanes/q-machine/viable-alternative'
LP='13a41a0ce77813b15e444d5e3121614e34864073dd839f9b5232c6e604cf5d70'
L=load(E/'native-c2-gamma3-linked-certificate.json',LP)
SPECS={
 'outer':(E/'native-c2-gamma3-outer-alpha-certificate.json','fd5cc9e714fe95b9465a06ea24da7479a6d129c69ceffc5d9fc3d6b03eb3f1fb'),
 'filter':(E/'native-c2-gamma3-filter-core-certificate.json','6aa63d77cc96e01e6afe1189d6e1f7b00ea657d062066308de80acc69f8065fc'),
 'well_param':(E/'native-c2-shared-well26support27-v2-certificate.json','1bc77186dd6c655491d1b33eb90f9d4b963809fbbcfef419d21a8a2117f60597'),
 'well_output':(E/'native-c2-gamma2-output-well-certificate.json','6791463a9b0e6bf4d8bfa9c9b595ef95931ba7808e4ce8c978c443aea1fee6c7'),
 'well_second':(E/'native-c2-gamma2-second-param-well-certificate.json','f1464ef3192da8aac6bbfed69eb4f48566f28176e731b49c89a1e76f58d84a55'),
 'domains':(QDIR/'native-domain-probe-schema-certificate.json','c4fbb57fa9b71ffa67c8c3b942244719b98b399e94402b8232c924db84950089'),
 'ops':(E/'native-gamma0-congruence-operations-certificate.json','6c1a1f09e6352562dd4fe34e6fc47e26871080eda845e45d440a05826a753f8a')}
certs={a:load(*sp)for a,sp in SPECS.items()}
APPIN='ebced80f458d0287c27727dde9c4b501e0ed9250d12f6c5794c30a694810660f'
G=load(E/'native-c2-gamma2-shared-app-certificate.json',APPIN);certs['shared_app']=G
OLDW=load(E/'native-c2-gamma0-output-well-certificate.json','ef43807b65295cf67e65130609649a3f70fb3e06dc7a960292235e5272ff0963')
maps={a:canon(c['terms'])for a,c in certs.items()};lm=canon(L['terms']);gm=maps['shared_app']
def clause(j,n):
 for _ in range(n):_,j=conj(j)
 return conj(j)[0]
oldg,newg=clause(op0,3),clause(np0,3)
assert oldg==om[6756] and newg==sm[11010]
def parts2(j,labels):
 ar,asu,br,bsu,tr,ts,x,y=labels
 da,j=allguard(j,ar);dsa,j=allguard(j,asu);wa,j=imp(j)
 dbb,j=allguard(j,br);dsb,j=allguard(j,bsu);wb,j=imp(j)
 dt,j=conj(exists(j,tr));dst,j=conj(exists(j,ts));wt,fil=conj(j)
 dx,j=allguard(fil,x);dy,matrix=allguard(j,y)
 lf,rf=conj(matrix);at,meet=imp(lf);assert imp(rf)==(meet,at)
 appR,choice=conj(meet);appA,appB=conj(choice)
 return {'WellA':wa,'WellB':wb,'WellT':wt,'Filter':fil,'Matrix':matrix,'AppT':at,'AppR':appR,'AppA':appA,'AppB':appB,'Choice':choice,'domains':[da,dsa,dbb,dsb,dt,dst,dx,dy]}
oparts=parts2(oldg,[12,21,3,14,22,23,6,7]);nparts=parts2(newg,[26,27,28,29,30,31,32,33])
fields=[('WellA',6540,9850),('WellB',6672,10037),('WellT',6563,10861),('Filter',6731,10985),('Matrix',6727,10981),('AppT',6569,10904),('AppR',6579,10913),('AppA',6585,10922),('AppB',6678,10931),('Choice',6719,10973)]
for k,a,b in fields:assert oparts[k]==om[a] and nparts[k]==sm[b]
assert om[6719]==And(om[6585],om[6678]) and sm[10973]==And(sm[10922],sm[10931])
oldD=lambda x:q(2,i(mk('R',num(1),num(2)),mk('R',num(x),num(2))))
actualD=lambda x:q(x+1,i(mk('R',num(1),num(x+1)),mk('R',num(x),num(x+1))))
assert oparts['domains']==[oldD(v)for v in (12,21,3,14,22,23,6,7)]
assert nparts['domains']==[actualD(v)for v in range(26,34)]
assert fv(oldg)=={1,17} and fv(newg)=={1,24}
old=substitute_free(oldg,17,24);ren={12:26,21:27,3:28,14:29,22:30,23:31};changes=Counter()
@lru_cache(None)
def move(j):
 t=ct[j]
 if t[0]in('NUM','R'):return j
 if t[0]=='I':return mk('I',move(t[1]),move(t[2]))
 assert t[0]=='Q';x=ct[t[1]][1];b=t[2];y=ren.get(x,x)
 if y!=x:assert y not in fv(b)-{x};changes[x]+=1;b=substitute_free(b,x,y)
 return q(y,move(b))
middle=move(old)
assert changes==Counter({x:1 for x in ren}) and db(old)==db(middle) and middle!=newg
midparts=parts2(middle,[26,27,28,29,30,31,6,7]);oldfilter=oparts['Filter']
for x,y in ((17,24),(12,26),(3,28),(22,30)):oldfilter=substitute_free(oldfilter,x,y)
assert midparts['Filter']==oldfilter
partial=q(32,i(oldD(32),q(33,i(oldD(33),nparts['Matrix']))))
expecteddefs={'OldAlignedGamma3':old,'OuterRenamedGamma3':middle,'ActualGamma3':newg,'OldAlignedFilter':oldfilter,'CanonicalAppsOldDomains':partial,'ActualFilter':nparts['Filter']}
assert {k:lm[v]for k,v in L['definitions'].items()}==expecteddefs and lm[L['output']]==i(old,newg)
assert fv(old)==fv(middle)==fv(newg)=={1,24} and fv(partial)==fv(oldfilter)=={1,24,26,28,30}
outer,fil=certs['outer'],certs['filter'];xm,fm=maps['outer'],maps['filter']
for alias in ('outer','well_output','well_second','shared_app'):
 c=certs[alias];assert c['templates'][:97]==P['templates'] and c['terms'][:len(P['terms'])]==P['terms'] and c['parent_certificate_sha256']==PP
assert fil['templates'][:99]==G['templates'] and fil['terms'][:len(G['terms'])]==G['terms'] and fil['parent_certificate_sha256']==APPIN
assert {k:xm[v]for k,v in outer['definitions'].items()}=={'OldAlignedP0Gamma3':old,'OuterRenamedGamma3':middle}
assert {k:fm[v]for k,v in fil['definitions'].items()}=={'OldAlignedGamma3Filter':oldfilter,'CanonicalAppsOldDomains':partial}
for child,m,a,b,nrows,ng in ((outer,xm,old,middle,10844,165),(fil,fm,oldfilter,partial,4313,121)):
 sc=child['templates'][-1];assert not sc['parameters'] and not sc['guards'] and m[sc['output']]==i(a,b)
 assert len(sc['proof'])==nrows and len(sc['disequalities'])==ng
 for u,v in sc['disequalities']:assert child['terms'][u][0]==child['terms'][v][0]=='NUM' and child['terms'][u][1]!=child['terms'][v][1]
# New Well conclusions are tied directly to the two parameter and output positions.
for alias,key,direction in [('well_param','WellA',-1),('well_second','WellB',-1),('well_output','WellT',1)]:
 c=certs[alias];m=maps[alias];sc=next(s for s in c['templates']if s['name']==c['roots'][-1]) if alias!='well_param' else next(s for s in c['templates']if s['name']=='actual9850ToOldWell26Support27')
 a,b=midparts[key],nparts[key];out=i(a,b)if direction==1 else i(b,a)
 assert m[sc['output']]==out and db(a)==db(b) and fv(a)==fv(b)
 assert not sc['parameters'] and not sc['guards']
 for x,y in sc['disequalities']:assert c['terms'][x][0]==c['terms'][y][0]=='NUM' and c['terms'][x][1]!=c['terms'][y][1]
# Compare every reconstructed native row/guard/order witness, without assuming
# that a permutation is itself an inference rule.
reconstructed={}
for alias,source,oldnames,newnames,startperm in [
 ('shared_app',C,['gamma0AppRowToCanonical','gamma0CanonicalAppToRow'],['gamma2AppRowToCanonical','gamma2CanonicalAppToRow'],28),
 ('well_output',OLDW,['oldWell28Support29ToActual10037'],['oldWell30Support31ToActual10861'],28),
 ('well_second',certs['well_param'],['actual9850ToOldWell26Support27'],['actual10037ToOldWell28Support29'],26)]:
 dst=certs[alias];dm=maps[alias];perm={n:n+2 for n in range(startperm,39)}|{39:startperm,40:startperm+1}
 assert set(perm)==set(perm.values()) and dst['reconstruction_permutation']=={str(k):v for k,v in perm.items()}
 @lru_cache(None)
 def trans(j):
  t=source['terms'][j]
  if t[0]=='NUM':return num(perm.get(t[1],t[1]))
  if t[0]=='VAR':return mk('VAR','gamma2App'if t[1]=='gamma0App'else t[1],t[2])
  return mk(t[0],trans(t[1]),trans(t[2]))
 n=0
 for on,nn in zip(oldnames,newnames):
  os=next(s for s in source['templates']if s['name']==on);ns=next(s for s in dst['templates']if s['name']==nn)
  assert [dm[j]for j in ns['parameters']]==[trans(j)for j in os['parameters']]
  for field in ('guards','disequalities'):assert [[dm[a],dm[b]]for a,b in ns[field]]==[[trans(a),trans(b)]for a,b in os[field]]
  assert dm[ns['output']]==trans(os['output']) and ns['endpoint']==os['endpoint'] and len(ns['proof'])==len(os['proof'])
  for r,t in zip(os['proof'],ns['proof']):
   assert r['rule']==t['rule'] and trans(r['formula'])==dm[t['formula']];rule=r['rule'];a,b=r['args'],t['args']
   if rule=='CALL':assert a[0]==b[0] and a[2]==b[2] and [trans(j)for j in a[1]]==[dm[j]for j in b[1]]
   elif rule=='MP':assert a==b
   elif rule=='GEN':assert trans(a[0])==dm[b[0]] and a[1]==b[1]
   elif rule=='R8':assert [trans(j)for j in a[:4]]==[dm[j]for j in b[:4]] and a[4]==b[4]
   else:assert [trans(j)for j in a]==[dm[j]for j in b]
   n+=1
 reconstructed[alias]=n
# Uniform App interface: determine actual capture binders, then inspect every
# symbolic disequality. Concrete diagnostics do not replace symbolic replay.
ROW=G['definitions']['row_parameter'];rv=gm[ROW];assert G['definitions']['members']==[32,33] and G['terms'][ROW]==['VAR','gamma2App','row']
a=oparts['AppT']
for x,y in ((6,32),(7,33)):a=substitute_free(a,x,y)
b=nparts['AppT']
def rowform(j,label):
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
sa,ca=rowform(a,22);sb,cb=rowform(b,30);assert ca=={5} and cb=={34}
for sc,left,right in zip(G['templates'][97:],[sa,sb],[sb,sa]):
 assert sc['parameters']==[ROW] and not sc['guards'] and gm[sc['output']]==i(left,right)
 variable=[]
 for x,y in sc['disequalities']:
  if ROW in(x,y):v=y if x==ROW else x;assert G['terms'][v][0]=='NUM';variable.append(G['terms'][v][1])
  else:assert G['terms'][x][0]==G['terms'][y][0]=='NUM' and G['terms'][x][1]!=G['terms'][y][1]
 assert sorted(variable)==[5,34]
for value,key,oldrow,oi,ni in [(24,'AppR',17,6579,10913),(26,'AppA',12,6585,10922),(28,'AppB',3,6678,10931),(30,'AppT',22,6569,10904)]:
 aa=oparts[key]
 for x,y in ((oldrow,value),(6,32),(7,33)):aa=substitute_free(aa,x,y)
 bb=nparts[key];info=G['instances'][str(value)]
 assert (info['old_clause_app_term'],info['actual_clause_app_term'])==(oi,ni) and gm[info['old']]==aa and gm[info['actual']]==bb and db(aa)==db(bb)
appcalls=Counter()
for r in fil['templates'][-1]['proof']:
 if r['rule']=='CALL' and r['args'][0]in G['roots']:
  v=fil['terms'][r['args'][1][0]];assert v[0]=='NUM';appcalls[r['args'][0],v[1]]+=1
assert appcalls==Counter({(name,z):1 for name in G['roots']for z in (24,26,28,30)})
# Strict replay of every finite parent and both new uniform schemas.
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
for name in ('composition','distribution'):
 sc=verified['ops'][name];pp=[maps['ops'][x]for x in sc['parameters']];assert not sc['guards']and not sc['disequalities']
 if name=='composition':a,b,c=pp;ex=i(i(a,b),i(i(b,c),i(a,c)))
 else:a,b,z=pp;ex=i(mk('Q',z,i(a,b)),i(mk('Q',z,a),mk('Q',z,b)))
 assert maps['ops'][sc['output']]==ex
def native(alias,name,args):
 c=certs[alias];allowed=set(c['roots'])|({'composition','distribution'}if alias=='ops'else set());assert name in allowed;s=verified[alias][name]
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
 assert(packet['old_gamma3_source_term'],packet['actual_gamma3_source_term'])==(6756,11010)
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
rows=check(L);assert len(rows)==108
gens=[(j,L['terms'][r['args'][0]][1])for j,r in enumerate(L['proof'])if r['rule']=='GEN'];assert set(z for _,z in gens)==set(range(26,34))
wellcalls=[(j,r['parent'],r['export'])for j,r in enumerate(L['proof'])if r['rule']=='CALL'and r['parent'].startswith('well_')]
assert len(wellcalls)==3
for j,alias,name in wellcalls:
 k={'well_param':'WellA','well_second':'WellB','well_output':'WellT'}[alias]
 assert rows[j]==(i(midparts[k],nparts[k])if alias=='well_output'else i(nparts[k],midparts[k]))
dc=[r for r in L['proof']if r['rule']=='CALL'and r['parent']=='domains'and r['export']=='domainFreshToProbe2']
assert sorted([[L['terms'][a][1]for a in r['args']]for r in dc])==[[32,33],[33,34]]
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
for alias in ('outer','filter','well_output','well_second'):
 for mode in ('guard','selfMP','GEN_forward','reverse'):
  c=copy.deepcopy(certs[alias]);s=c['templates'][-1];term,put,ix=putter(c['terms'])
  if mode=='guard':del s['disequalities'][len(s['disequalities'])//2]
  elif mode=='selfMP':j,r=next((j,r)for j,r in enumerate(s['proof'])if r['rule']=='MP');r['args'][0]=j
  elif mode=='GEN_forward':next(r for r in s['proof']if r['rule']=='GEN')['args'][1]=len(s['proof'])
  else:a,b=imp(maps[alias][s['output']]);s['output']=put(i(b,a));s['proof'][s['endpoint']]['formula']=s['output']
  reject(c,alias+'_'+mode,replay)
for idx in (97,98):
 for forbidden in (5,34):
  c=copy.deepcopy(G);s=c['templates'][idx];k=next(j for j,pair in enumerate(s['disequalities'])if ROW in pair and any(c['terms'][x]==['NUM',forbidden]for x in pair));del s['disequalities'][k];reject(c,str(idx)+'_missing_symbolic_guard'+str(forbidden),replay)
# Genuine numeric CALL diagnostics omit impossible reflexive assumptions.
valid=[]
for value in (0,1,32,33,100,4096,5,34):
 c=copy.deepcopy(G);term,put,ix=putter(c['terms'])
 @lru_cache(None)
 def inst(j):
  if j==ROW:return term('NUM',value)
  t=c['terms'][j];return j if t[0]in('NUM','VAR')else term(t[0],inst(t[1]),inst(t[2]))
 for source in G['templates'][97:]:
  output=inst(source['output']);guards=[[inst(a),inst(b)]for a,b in source['disequalities']];guards=[g for g in guards if g[0]!=g[1]]
  c['templates'].append({'name':source['name']+'Diagnostic'+str(value),'parameters':[],'guards':[],'disequalities':guards,'output':output,'proof':[{'rule':'CALL','args':[source['name'],[term('NUM',value)],[]],'formula':output}],'endpoint':0})
 if value in (5,34):reject(c,'actual_forbidden_CALL'+str(value),replay)
 else:d,_,_,_=replay(c);assert len(d)==101;valid.append(value)
for mode in ('replace_AND_by_OR','wrong_negative_App_direction'):
 c=copy.deepcopy(fil);s=c['templates'][-1];term,put,ix=putter(c['terms'])
 if mode=='replace_AND_by_OR':
  meet=And(nparts['AppR'],i(neg(nparts['AppA']),nparts['AppB']));matrix=And(i(nparts['AppT'],meet),i(meet,nparts['AppT']));out=q(32,i(oldD(32),q(33,i(oldD(33),matrix))))
  s['output']=put(i(oldfilter,out));s['proof'][s['endpoint']]['formula']=s['output']
 else:next(r for r in s['proof']if r['rule']=='CALL'and r['args'][0]=='gamma2CanonicalAppToRow')['args'][0]='gamma2AppRowToCanonical'
 reject(c,mode,replay)
for mode in ('wrong_parent','invented_rule','wrong_clause','reverse_output','drop_input','self_MP','GEN_forward','wrong_GEN_binder','wrong_first_Well','wrong_second_Well','wrong_output_Well','domain32_k32','wrong_final_dependency'):
 c=copy.deepcopy(L);term,put,ix=putter(c['terms'])
 if mode=='wrong_parent':c['parent_pins']['filter']='0'*64
 elif mode=='invented_rule':c['proof'][0]['rule']='SUBST'
 elif mode=='wrong_clause':c['actual_gamma3_source_term']=10970
 elif mode=='reverse_output':c['output']=put(i(newg,old))
 elif mode=='drop_input':c['output']=put(newg)
 elif mode=='self_MP':j,r=next((j,r)for j,r in enumerate(c['proof'])if r['rule']=='MP');r['args'][0]=j
 elif mode=='GEN_forward':next(r for r in c['proof']if r['rule']=='GEN')['args'][1]=len(c['proof'])
 elif mode=='wrong_GEN_binder':next(r for r in c['proof']if r['rule']=='GEN')['args'][0]=term('NUM',6)
 elif mode.startswith('wrong_')and mode.endswith('_Well'):
  alias={'wrong_first_Well':'well_param','wrong_second_Well':'well_second','wrong_output_Well':'well_output'}[mode];r=next(r for r in c['proof']if r['rule']=='CALL'and r['parent']==alias);r['parent']='well_output'if alias!='well_output'else 'well_second'
 elif mode=='domain32_k32':next(r for r in c['proof']if r['rule']=='CALL'and r['parent']=='domains'and r['export']=='domainFreshToProbe2')['args'][1]=term('NUM',32)
 else:c['proof'][-1]['args'][1]=0
 reject(c,'link_'+mode,check)
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'INDEPENDENT_COMPLETE_GAMMA3_NATIVE_LINK_PASS','certificate_sha256':LP,'checker_sha256':hashlib.sha256(REVIEW.read_bytes()).hexdigest(),'adapted_checker_sha256':ADAPTED_FROM,'handoff_sha256':HANDOFF,'reader_sha256':RP,'source_sha256':SP,'whole_witness_sha256':OP,'parent_pins':L['parent_pins'],'shared_App_pin':APPIN,'replayed_templates':{k:len(v)for k,v in verified.items()},'source_clause_positions':[6756,11010],'old_P_P0':[7415,7385],'actual_P_P0':[11490,11484],'source_fields':fields,'outer_binder_map':ren,'reconstructed_primitive_rows':reconstructed,'App_capture_guards':[5,34],'App_allowed_diagnostics':valid,'linked_rows':len(rows),'GEN_rows_labels':gens,'parameter_and_output_Well_calls':wellcalls,'negative_controls':negative,'seconds':time.monotonic()-START,'scope':'Complete forward Gamma3 intersection at locally aligned free row24, including all new uniform App and Well leaves. No outer P alpha/full P0/P/U/X0/Zero or kernel theorem.'}
assert report['seconds']<25
out=REVIEW.parent/'gamma3-complete-linked-independent-check.json';assert not out.exists();out.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report))
