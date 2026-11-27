"""Independent source, native-child and linked-DAG audit of full C2 Gamma1."""
from pathlib import Path
from functools import lru_cache
from collections import Counter
from datetime import datetime,timezone
import ast,copy,json,hashlib,time
H=Path(__file__).resolve().parent
seed=H/'check-gamma0-shared-app-independent.py'
assert hashlib.sha256(seed.read_bytes()).hexdigest()=='1f7f211d29bdc9971e1f078cfb54e0f85a45f2db488cda7c979299d642bc8b38'
# Only the accepted source decoding prefix; no producer or old tests execute.
body=[]
for st in ast.parse(seed.read_text(encoding='utf-8-sig')).body:
 if isinstance(st,ast.Assign) and any(isinstance(t,ast.Name) and t.id=='a' for t in st.targets):break
 body.append(st)
exec(compile(ast.Module(body=body,type_ignores=[]),str(seed),'exec'),globals())
QDIR=W/'lanes/q-machine/viable-alternative'
LP='a7f33bed4da7795c6462c7f8688c7ef69f54fe99806949ec736615b19592d874'
L=load(E/'native-c2-gamma1-linked-certificate.json',LP)
SPECS={
 'outer':(E/'native-c2-gamma1-outer-alpha-certificate.json','023df11ce54038204a2ffabd8ffabf712e31cfbc7305429224f24a0a59baf555'),
 'filter':(E/'native-c2-gamma1-filter-core-v2-certificate.json','355de96ca0ff6cabd5b9704e964948f2e59894e04ac508f3d8b59b0bfe31c753'),
 'well_param':(E/'native-c2-shared-well26support27-v2-certificate.json','1bc77186dd6c655491d1b33eb90f9d4b963809fbbcfef419d21a8a2117f60597'),
 'well_output':(E/'native-c2-gamma0-output-well-certificate.json','ef43807b65295cf67e65130609649a3f70fb3e06dc7a960292235e5272ff0963'),
 'domains':(QDIR/'native-domain-probe-schema-certificate.json','c4fbb57fa9b71ffa67c8c3b942244719b98b399e94402b8232c924db84950089'),
 'ops':(E/'native-gamma0-congruence-operations-certificate.json','6c1a1f09e6352562dd4fe34e6fc47e26871080eda845e45d440a05826a753f8a')}
certs={a:load(*sp)for a,sp in SPECS.items()};certs['shared_app']=C
maps={a:canon(c['terms'])for a,c in certs.items()};lm=canon(L['terms'])
# Select clause index1 in the attached P0 conjunction, not a loose term ID.
_,j=conj(op0);oldg,_=conj(j);_,j=conj(np0);newg,_=conj(j)
assert oldg==om[6649] and newg==sm[10799]
oparts=filterparts(oldg,[12,21,22,23,6,7]);nparts=filterparts(newg,[26,27,28,29,30,31])
assert oparts['Filter']==om[6629] and nparts['Filter']==sm[10779]
assert oparts['AppA']==om[6586]==neg(om[6585])
assert nparts['AppA']==sm[10147]==neg(sm[10107])
assert oparts['AppT']==om[6569] and oparts['AppR']==om[6579]
assert nparts['AppT']==sm[10080] and nparts['AppR']==sm[10098]
assert fv(oldg)=={1,17} and fv(newg)=={1,24}
old=substitute_free(oldg,17,24);ren={12:26,21:27,22:28,23:29};changes=Counter()
@lru_cache(None)
def move(j):
 t=ct[j]
 if t[0]in('NUM','R'):return j
 if t[0]=='I':return mk('I',move(t[1]),move(t[2]))
 assert t[0]=='Q';x=ct[t[1]][1];b=t[2];y=ren.get(x,x)
 if y!=x:
  assert y not in fv(b)-{x};changes[x]+=1;b=substitute_free(b,x,y)
 return q(y,move(b))
middle=move(old)
assert changes==Counter({12:1,21:1,22:1,23:1}) and db(old)==db(middle) and middle!=newg
mparts=filterparts(middle,[26,27,28,29,6,7]);oldfilter=oparts['Filter']
for x,y in ((17,24),(12,26),(22,28)):oldfilter=substitute_free(oldfilter,x,y)
assert mparts['Filter']==oldfilter
oldD=lambda x:q(2,i(mk('R',num(1),num(2)),mk('R',num(x),num(2))))
partial=q(30,i(oldD(30),q(31,i(oldD(31),nparts['Matrix']))))
expecteddefs={'OldAlignedGamma1':old,'OuterRenamedGamma1':middle,'ActualGamma1':newg,'OldAlignedFilter':oldfilter,'CanonicalAppsOldDomains':partial,'ActualFilter':nparts['Filter']}
assert {k:lm[v]for k,v in L['definitions'].items()}==expecteddefs
assert lm[L['output']]==i(old,newg) and len(L['proof'])==90
assert fv(old)==fv(middle)==fv(newg)=={1,24} and fv(partial)==fv(oldfilter)=={1,24,26,28}
# The outer and filter children retain their exact accepted parents.
outer,fil=certs['outer'],certs['filter'];xm,fm=maps['outer'],maps['filter']
assert len(outer['templates'])==98 and outer['templates'][:97]==P['templates'] and outer['terms'][:len(P['terms'])]==P['terms']
assert outer['parent_certificate_sha256']==PP
assert len(fil['templates'])==106 and fil['templates'][:105]==C['templates'] and fil['terms'][:len(C['terms'])]==C['terms']
assert fil['parent_certificate_sha256']==CP
assert {k:xm[v]for k,v in outer['definitions'].items()}=={'OldAlignedP0Gamma1':old,'OuterRenamedGamma1':middle}
assert {k:fm[v]for k,v in fil['definitions'].items()}=={'OldAlignedGamma1Filter':oldfilter,'CanonicalAppsOldDomains':partial}
for child,m,a,b,nrows,ng in ((outer,xm,old,middle,6632,100),(fil,fm,oldfilter,partial,3891,115)):
 sc=child['templates'][-1];assert not sc['parameters'] and not sc['guards'] and m[sc['output']]==i(a,b)
 assert len(sc['proof'])==nrows and len(sc['disequalities'])==ng
 for u,v in sc['disequalities']:assert child['terms'][u][0]==child['terms'][v][0]=='NUM' and child['terms'][u][1]!=child['terms'][v][1]
assert (outer['old_gamma1_source_term'],outer['old_p0_source_term'],outer['actual_p_source_term'],outer['ultimate_actual_gamma1_source_term'],outer['actual_c2_p0_source_term'])==(6649,7385,11490,10799,11484)
assert (fil['old_filter_source_term'],fil['ultimate_actual_filter_source_term'],fil['actual_gamma1_source_term'])==(6629,10779,10799)
# Both polarities of every shared App are actually consumed, including negated row26.
appcalls=Counter()
for r in fil['templates'][-1]['proof']:
 if r['rule']=='CALL' and r['args'][0]in('gamma0AppRowToCanonical','gamma0CanonicalAppToRow'):
  assert len(r['args'][1])==1;v=fil['terms'][r['args'][1][0]];assert v[0]=='NUM';appcalls[r['args'][0],v[1]]+=1
assert appcalls==Counter({(name,z):1 for name in ('gamma0AppRowToCanonical','gamma0CanonicalAppToRow') for z in (24,26,28)})
# Strict finite proof reader. There is no alias, loose alpha or substitution rule.
rp=H/'check-native-library-q218.py';RP='b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750'
assert hashlib.sha256(rp.read_bytes()).hexdigest()==RP
body=[]
for st in ast.parse(rp.read_text()).body:
 if isinstance(st,ast.Assign) and isinstance(st.targets[0],ast.Tuple):break
 body.append(st)
env={'__file__':str(rp)};exec(compile(ast.Module(body=body,type_ignores=[]),str(rp),'exec'),env);replay=env['ns']['replay'];verified={};rulecounts={}
for alias,c in certs.items():
 assert time.monotonic()-START<25
 assert not any(r['rule']=='CODE_ALIAS_R00'for s in c['templates']for r in s['proof'])
 verified[alias],_,_,rulecounts[alias]=replay(c)
# Two already checked closed helpers are used from the ops prefix, although
# its roots metadata lists only the two newly added endpoints. Verify their
# statements here; importing any replayed closed template is legitimate.
for name in ('composition','distribution'):
 sc=verified['ops'][name];pp=[maps['ops'][x] for x in sc['parameters']]
 assert not sc['guards'] and not sc['disequalities']
 if name=='composition':
  a,b,c=pp;expected=i(i(a,b),i(i(b,c),i(a,c)))
 else:
  a,b,z=pp;expected=i(mk('Q',z,i(a,b)),i(mk('Q',z,a),mk('Q',z,b)))
 assert maps['ops'][sc['output']]==expected
# This checker imports explicit closed exports of actually replayed parents. Symbolic
# substitution instantiates schemas; every mapped side condition is checked.
def native(alias,name,args):
 c=certs[alias];allowed=set(c['roots'])|({'composition','distribution'} if alias=='ops' else set());assert name in allowed;s=verified[alias][name]
 assert len(args)==len(s['parameters']) and not s['guards'];sub=dict(zip(s['parameters'],args))
 @lru_cache(None)
 def val(j):
  if j in sub:return sub[j]
  t=c['terms'][j]
  if t[0]=='NUM':return mk(*t)
  assert t[0]in('I','Q','R','E');return mk(t[0],val(t[1]),val(t[2]))
 for x,y in s['disequalities']:
  u,v=ct[val(x)],ct[val(y)];assert u[0]==v[0]=='NUM' and u[1]!=v[1]
 return val(s['output'])
def check(packet):
 assert packet['parent_pins']=={k:v[1]for k,v in SPECS.items()}
 assert packet['full_x0_sha256']==SP and packet['whole_witness_sha256']==OP
 assert (packet['old_gamma1_source_term'],packet['actual_gamma1_source_term'])==(6649,10799)
 pm=canon(packet['terms']);assert {k:pm[v]for k,v in packet['definitions'].items()}==expecteddefs
 out=[]
 for j,r in enumerate(packet['proof']):
  rule=r['rule'];args=r['args']
  if rule=='CALL':f=native(r['parent'],r['export'],[pm[a]for a in args])
  elif rule=='MP':
   assert len(args)==2 and all(type(k)is int and 0<=k<j for k in args)
   a,b=imp(out[args[0]]);assert a==out[args[1]];f=b
  else:
   assert rule=='GEN' and len(args)==2;z,k=args
   assert type(k)is int and 0<=k<j and ct[pm[z]][0]=='NUM';f=mk('Q',pm[z],out[k])
  assert f==pm[r['formula']];out.append(f)
 assert packet['endpoint']==len(out)-1 and out[-1]==pm[packet['output']]==i(old,newg)
 return out
rows=check(L);gens=[(j,L['terms'][r['args'][0]][1])for j,r in enumerate(L['proof'])if r['rule']=='GEN']
assert set(z for _,z in gens)=={26,27,28,29,30,31}
# Constructor support can be extended in corrupted packets, but never accepted
# merely because metadata or an endpoint label says it is correct.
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
 sc=certs[alias]['templates'][-1]
 for k in (0,len(sc['disequalities'])//2,len(sc['disequalities'])-1):
  b=copy.deepcopy(certs[alias]);del b['templates'][-1]['disequalities'][k];reject(b,alias+'_missing_guard_'+str(k),replay)
 for mode in ('unpaid_ALPHA','self_MP','GEN_forward','reverse_endpoint'):
  b=copy.deepcopy(certs[alias]);s=b['templates'][-1];term,put,ix=putter(b['terms'])
  if mode=='unpaid_ALPHA':s['proof'][0]['rule']='ALPHA'
  elif mode=='self_MP':
   j,r=next((j,r)for j,r in enumerate(s['proof'])if r['rule']=='MP');r['args'][0]=j
  elif mode=='GEN_forward':next(r for r in s['proof']if r['rule']=='GEN')['args'][1]=len(s['proof'])
  else:
   a,bout=imp(maps[alias][s['output']]);s['output']=put(i(bout,a));s['proof'][s['endpoint']]['formula']=s['output']
  reject(b,alias+'_'+mode,replay)
# Negation and variance mutations target the actual filter proof, not metadata.
for mode in ('replace_negative_matrix_by_positive','reverse_negated_app_call','wrong_row26'):
 b=copy.deepcopy(fil);sc=b['templates'][-1];term,put,ix=putter(b['terms'])
 if mode=='replace_negative_matrix_by_positive':
  positive=And(i(nparts['AppT'],And(nparts['AppR'],sm[10107])),i(And(nparts['AppR'],sm[10107]),nparts['AppT']))
  pos=q(30,i(oldD(30),q(31,i(oldD(31),positive))))
  sc['output']=put(i(oldfilter,pos));sc['proof'][sc['endpoint']]['formula']=sc['output']
 else:
  r=next(r for r in sc['proof']if r['rule']=='CALL'and r['args'][0]=='gamma0CanonicalAppToRow'and b['terms'][r['args'][1][0]]==['NUM',26])
  if mode=='reverse_negated_app_call':r['args'][0]='gamma0AppRowToCanonical'
  else:r['args'][1][0]=term('NUM',24)
 reject(b,mode,replay)
for mode in ('wrong_parent','invented_export','invented_rule','wrong_clause','positive_Gamma0','reverse_output','drop_input','self_MP','GEN_forward','wrong_GEN_binder','wrong_final_dependency','wrong_filter_import'):
 b=copy.deepcopy(L);term,put,ix=putter(b['terms'])
 if mode=='wrong_parent':b['parent_pins']['filter']='0'*64
 elif mode=='invented_export':b['proof'][0]['export']='UnprovedGamma1'
 elif mode=='invented_rule':b['proof'][0]['rule']='AXIOM'
 elif mode=='wrong_clause':b['actual_gamma1_source_term']=10767
 elif mode=='positive_Gamma0':b['output']=put(i(old,ng))
 elif mode=='reverse_output':b['output']=put(i(newg,old))
 elif mode=='drop_input':b['output']=put(newg)
 elif mode=='self_MP':
  j,r=next((j,r)for j,r in enumerate(b['proof'])if r['rule']=='MP');r['args'][0]=j
 elif mode=='GEN_forward':next(r for r in b['proof']if r['rule']=='GEN')['args'][1]=len(b['proof'])
 elif mode=='wrong_GEN_binder':next(r for r in b['proof']if r['rule']=='GEN')['args'][0]=term('NUM',6)
 elif mode=='wrong_final_dependency':b['proof'][-1]['args'][1]=0
 else:next(r for r in b['proof']if r['rule']=='CALL'and r['parent']=='filter')['parent']='outer'
 reject(b,'link_'+mode,check)
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'INDEPENDENT_COMPLETE_GAMMA1_NATIVE_LINK_PASS','certificate_sha256':LP,'checker_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'reader_sha256':RP,'source_sha256':SP,'whole_witness_sha256':OP,'parent_pins':L['parent_pins'],'replayed_templates':{k:len(v)for k,v in verified.items()},'old_P_P0_Gamma1_Filter':[7415,7385,6649,6629],'actual_P_P0_Gamma1_Filter':[11490,11484,10799,10779],'negative_App_pairs':[[6586,6585],[10147,10107]],'outer_binder_map':ren,'outer_rows_guards':[6632,100],'filter_rows_guards':[3891,115],'filter_app_calls':[list(k)+[v]for k,v in appcalls.items()],'linked_rows':len(rows),'GEN_rows_labels':gens,'negative_controls':negative,'seconds':time.monotonic()-START,'scope':'Complete forward Gamma1 clause conversion after local free row17-to24 alignment. Exact negative-App matrix and source occurrence. Does not prove outer P alpha, other Gamma clauses, full P/P0/U, X0, Zero or a kernel theorem.'}
assert report['seconds']<25
out=H/'gamma1-complete-linked-independent-check.json';assert not out.exists();out.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report))
