"""Exact output-P Gamma1 with fresh native components and closed linked consumption."""
from pathlib import Path
from functools import lru_cache
from datetime import datetime,timezone
import ast,copy,hashlib,json,time,traceback
from output_common import setup,HERE,W,E,K,M,INDEX,KEYS
START=time.monotonic();QM=W/'lanes/q-machine/viable-alternative'
OUT=HERE/('native-output-gamma'+str(INDEX)+'-complete-linked-certificate.json');REC=HERE/'complete-generation.json';assert not OUT.exists()and not REC.exists()
prior_seconds=sum(json.loads(p.read_text())['seconds']for p in HERE.glob('*-generation.json'))
assert prior_seconds<15
PINS={
 'outer':('native-output-gamma1-outer-certificate.json','d7efb0fe555db0fcb92aa65f8549a61e1bac118cf2b68424d2f57e9e32cb7136'),
 'witness':('native-output-gamma1-witness-certificate.json','b5b5516ad4d6297fbf4724a907f5ed91799083055bdaa0894c30203da093920d'),
 'parameter_well':('native-output-gamma1-parameter_well-certificate.json','ae62b14639775872574ac8366bcfdd06fbc62482dfab6611ea2f1f34143e5c5f'),
 'output_well':('native-output-gamma1-output_well-certificate.json','2b0ec1e8571a4c2ded96017ebcd53ced2965d0e436394fb2ec81d7888258e07f'),
 'filter':('native-output-gamma1-filter-certificate.json','68b7308bbf439535b5c8ebb92c64ee5232641922a93071e9b3839dfc3bcccb64'),
 'domain':(QM/'native-domain-probe-schema-certificate.json','c4fbb57fa9b71ffa67c8c3b942244719b98b399e94402b8232c924db84950089'),
 'ops':(K/'native-neighborhood-probe-change-certificate.json','65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c')}
report={'utc':datetime.now(timezone.utc).isoformat(),'producer_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'setup_sha256':hashlib.sha256((HERE/'output_common.py').read_bytes()).hexdigest(),'prior_production_seconds':prior_seconds}
try:
 g=setup(START);P={};FILES={};HASHES={}
 for k,(p,pin)in PINS.items():
  p=HERE/p if isinstance(p,str)else p;raw=p.read_bytes();assert len(raw)<3*1048576 and hashlib.sha256(raw).hexdigest()==pin
  P[k]=json.loads(raw);assert len(P[k]['terms'])<50000;FILES[k]=str(p.relative_to(W)).replace('\\','/');HASHES[k]=pin
 # The working DAG imports only the source formulas and called schema instances.
 ts=[];ix={}
 def mk(*t):
  if t not in ix:assert len(ts)<50000;ix[t]=len(ts);ts.append(t)
  return ix[t]
 N=lambda n:mk('NUM',n);I=lambda a,b:mk('I',a,b);Q=lambda n,a:mk('Q',N(n),a);F=N(1)
 NEG=lambda a:I(a,F);AND=lambda a,b:NEG(I(a,NEG(b)));EX=lambda n,a:NEG(Q(n,NEG(a)))
 @lru_cache(None)
 def fromast(a):
  if a[0]=='F':return F
  if a[0]in('R','E'):return mk(a[0],N(a[1]),N(a[2]))
  if a[0]=='I':return I(fromast(a[1]),fromast(a[2]))
  assert a[0]=='Q';return Q(a[1],fromast(a[2]))
 keys=KEYS
 D={k:fromast(g[k])for k in keys}
 globals().update(D)
 def imp(j):assert ts[j][0]=='I';return ts[j][1:]
 # Replay the actual finite parent libraries, never receipts or unverified exports.
 checker=M/'check-native-library-q218.py';assert hashlib.sha256(checker.read_bytes()).hexdigest()=='b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750';body=[]
 for st in ast.parse(checker.read_text()).body:
  if isinstance(st,ast.Assign)and isinstance(st.targets[0],ast.Tuple):break
  body.append(st)
 env={'__file__':str(checker)};exec(compile(ast.Module(body=body,type_ignores=[]),str(checker),'exec'),env);replay=env['ns']['replay']
 proved={};native=[]
 def reached(proof,endpoint):
  seen=set();todo=[endpoint]
  while todo:
   j=todo.pop();assert type(j)is int and 0<=j<len(proof)
   if j in seen:continue
   seen.add(j);r=proof[j]
   if r['rule']=='MP':todo.extend(r['args'])
   elif r['rule']=='GEN':todo.append(r['args'][1])
  return seen
 for key,c in P.items():
  assert c['source_pin']=='70cfd2c7fb18e49ac47d0e2ce9b578f4d3ef69943a8bad1efd72d167cea5ddfd'
  if key not in('domain','ops'):assert c['templates'][:97]==P['ops']['templates']and c['terms'][:len(P['ops']['terms'])]==P['ops']['terms']
  before=time.monotonic();done,sz,dep,ct=replay(c);assert not ct.get('CODE_ALIAS_R00',0);proved[key]=done
  item={'parent':key,'sha256':HASHES[key],'templates':len(done),'seconds':time.monotonic()-before}
  if key not in('domain','ops'):
   root=c['templates'][-1];assert len(reached(root['proof'],root['endpoint']))==len(root['proof']);item['root_rows_reached']=len(root['proof'])
  native.append(item)
  assert prior_seconds+time.monotonic()-START<20
 NAMES={k:P[k]['roots'][0]for k in ('outer','witness','filter','parameter_well','output_well')}
 ALLOWED={k:{n}for k,n in NAMES.items()};ALLOWED.update(domain={'domainFreshToProbe2','domainProbe2ToFresh'},ops={'composition','k','nativeS','distribution'})
 def formula(key,name,args):
  assert key in proved and name in ALLOWED[key];c=P[key];s=proved[key][name]
  assert len(args)==len(s['parameters'])and not s['guards'];sub=dict(zip(s['parameters'],args))
  @lru_cache(None)
  def go(j):
   if j in sub:return sub[j]
   a=c['terms'][j]
   if a[0]=='NUM':return mk(*a)
   assert a[0]in('I','Q','R','E');return mk(a[0],go(a[1]),go(a[2]))
  for a,b in s['disequalities']:
   aa,bb=ts[go(a)],ts[go(b)];assert aa[0]==bb[0]=='NUM'and aa[1]!=bb[1]
  return go(s['output'])
 EXPECT={'outer':I(Zp,Z),'witness':I(Ca,Cc),'filter':I(Fi,Fc),'parameter_well':I(PWc,PWi),'output_well':I(Wi,Wc)}
 for k,v in EXPECT.items():assert formula(k,NAMES[k],[])==v,(k,'wrong exact component')
 rows=[]
 def add(rule,args,f,**kw):rows.append({'rule':rule,'args':list(args),'formula':f,**kw});return len(rows)-1
 def call(k,n,args):return add('CALL',args,formula(k,n,args),parent=k,export=n)
 def use(k):return call(k,NAMES[k],[])
 def mp(a,b):x,y=imp(rows[a]['formula']);assert x==rows[b]['formula'];return add('MP',[a,b],y)
 def compose(a,b):x,y=imp(rows[a]['formula']);yy,z=imp(rows[b]['formula']);assert y==yy;return mp(mp(call('ops','composition',[x,y,z]),a),b)
 def under(d,a):x,y=imp(rows[a]['formula']);q=mp(call('ops','k',[I(x,y),d]),a);return mp(call('ops','nativeS',[d,x,y]),q)
 def lift(z,a):x,y=imp(rows[a]['formula']);q=add('GEN',[N(z),a],Q(z,rows[a]['formula']));return mp(call('ops','distribution',[x,y,N(z)]),q)
 def contrap(a):x,y=imp(rows[a]['formula']);return mp(call('ops','composition',[x,y,F]),a)
 def left_and(a,b):x,y=imp(rows[a]['formula']);return contrap(mp(call('ops','composition',[x,y,NEG(b)]),a))
 def right_and(a,b):return contrap(under(a,contrap(b)))
 def exlift(z,a):return contrap(lift(z,contrap(a)))
 def change_imp(back,forward):
  new,old=imp(rows[back]['formula']);x,y=imp(rows[forward]['formula'])
  keep=under(old,forward);change=mp(call('ops','composition',[new,old,y]),back);return compose(keep,change)
 def domain(row,old,new):return compose(call('domain','domainFreshToProbe2',[N(row),N(old)]),call('domain','domainProbe2ToFresh',[N(row),N(new)]))
 # Change only witness domain probes, keeping the two witnesses and payload.
 pdr=domain(32,33,38);pds=domain(33,34,39)
 assert rows[pdr]['formula']==I(di32,dc32)and rows[pds]['formula']==I(di33,dc33)
 supp=exlift(33,left_and(pds,payload_i))
 innerdom=exlift(32,compose(left_and(pdr,EX(33,AND(di33,payload_i))),right_and(dc32,supp)))
 assert rows[innerdom]['formula']==I(Ci,Cm)
 # Well and the whole positive/negative App filter use the same witnesses.
 pw,pf=use('output_well'),use('filter')
 wf=compose(left_and(pw,Fi),right_and(Wc,pf));assert rows[wf]['formula']==I(payload_i,payload_c)
 field=exlift(32,right_and(dc32,exlift(33,right_and(dc33,wf))))
 assert rows[field]['formula']==I(Cm,Ca)
 inner=compose(compose(innerdom,field),use('witness'));assert rows[inner]['formula']==I(Ci,Cc)
 parameter_condition=change_imp(use('parameter_well'),inner)
 assert rows[parameter_condition]['formula']==I(I(PWi,Ci),I(PWc,Cc))
 # The two universal-domain arrows and parameter Well are contravariant.
 pd31=domain(31,37,32);pd30=domain(30,36,31)
 assert rows[pd31]['formula']==I(dc31,di31)and rows[pd30]['formula']==I(dc30,di30)
 params=lift(30,change_imp(pd30,lift(31,change_imp(pd31,parameter_condition))))
 assert rows[params]['formula']==I(A,Zp)
 final=compose(params,use('outer'));assert rows[final]['formula']==I(A,Z)
 # Serialize only reached formula nodes, without expanding proof DAGs or syntax trees.
 terms=[];pool={}
 @lru_cache(None)
 def put(j):
  a=ts[j];q=a if a[0]=='NUM'else(a[0],put(a[1]),put(a[2]))
  if q not in pool:pool[q]=len(terms);terms.append(list(q))
  return pool[q]
 serial=[]
 for r in rows:
  rr=copy.deepcopy(r);rr['formula']=put(r['formula'])
  if r['rule']=='CALL':rr['args']=[put(v)for v in r['args']]
  if r['rule']=='GEN':rr['args'][0]=put(r['args'][0])
  serial.append(rr)
 sourcepins={k:g[v]for k,v in [('canonical_X0','XPIN'),('intermediate_U','UPIN'),('field_intake','DPIN')]}
 sourcepins['output_intake']='2be21faced617af54569fff9584de5d31241d98400f58a3d39c558d334b7f2aa'
 positions=g['source_positions']
 scope='Complete exact output-P Gamma'+str(INDEX)+' implication from intermediate to canonical after ambient33->28; all parameter and witness domains, complete Well conditions and full App filter. Same output witnesses32/33. No complete P0/P/U/X0, kernel or literal-machine theorem.'
 cert={'format':'complete-canonical-output-p-gamma'+str(INDEX)+'-linked-v1','export':'intermediateOutputPGamma'+str(INDEX)+'ToCanonical','terms':terms,'parent_pins':HASHES,'parent_files':FILES,'source_pins':sourcepins,'source_positions':positions,'definitions':{k:put(v)for k,v in D.items()},'proof':serial,'endpoint':final,'output':put(I(A,Z)),'scope':scope}

 def importer(c):
  @lru_cache(None)
  def go(j):
   a=c['terms'][j];return mk(*a)if a[0]=='NUM'else mk(a[0],go(a[1]),go(a[2]))
  return go
 def check(c):
  assert c['format']==cert['format']and c['export']==cert['export']and c['parent_pins']==HASHES and c['parent_files']==FILES
  assert c['source_pins']==sourcepins and c['source_positions']==positions
  im=importer(c);assert{k:im(v)for k,v in c['definitions'].items()}==D
  result=[];uses=[];gens=[]
  for j,r in enumerate(c['proof']):
   if r['rule']=='CALL':
    v=formula(r['parent'],r['export'],[im(a)for a in r['args']]);uses.append((r['parent'],r['export']))
   elif r['rule']=='MP':
    a,b=r['args'];assert type(a)is type(b)is int and 0<=a<j and 0<=b<j;x,v=imp(result[a]);assert x==result[b]
   else:
    assert r['rule']=='GEN';z,a=r['args'];assert type(a)is int and 0<=a<j and ts[im(z)][0]=='NUM';v=mk('Q',im(z),result[a]);gens.append(ts[im(z)][1])
   assert v==im(r['formula']);result.append(v)
  assert c['endpoint']==len(result)-1 and im(c['output'])==result[-1]==I(A,Z)
  assert{p for p,n in uses}==set(PINS)and gens==[33,32,33,32,31,30]
  assert len(reached(c['proof'],c['endpoint']))==len(c['proof'])
  return result
 raw=(json.dumps(cert,separators=(',',':'))+'\n').encode();assert len(raw)<3*1048576 and len(terms)<50000 and len(ts)<50000
 with OUT.open('xb')as f:f.write(raw)
 saved=json.loads(OUT.read_bytes());check(saved);negative=[]
 def reject(n,edit):
  bad=copy.deepcopy(saved);edit(bad)
  try:check(bad)
  except(AssertionError,KeyError,IndexError,TypeError,ValueError):negative.append(n)
  else:raise AssertionError(('corruption accepted',n))
 reject('forged native parent',lambda q:q['parent_pins'].__setitem__('filter','0'*64))
 reject('unchecked substitution',lambda q:q['proof'][0].__setitem__('rule','SUBST'))
 mi=next(j for j,r in enumerate(serial)if r['rule']=='MP');gi=next(j for j,r in enumerate(serial)if r['rule']=='GEN')
 reject('future MP',lambda q:q['proof'][mi]['args'].__setitem__(0,mi))
 reject('future GEN',lambda q:q['proof'][gi]['args'].__setitem__(1,gi))
 reject('unconditional target',lambda q:q.__setitem__('output',q['definitions']['Z']))
 reject('reversed whole implication',lambda q:q.__setitem__('output',put(I(Z,A))))
 reject('wrong ambient input row26',lambda q:q['definitions'].__setitem__('Z',put(fromast(g['subst'](g['Z'],28,26)))))
 reject('wrong parameter Well direction',lambda q:q['definitions'].__setitem__('PWi',q['definitions']['PWc']))
 reject('changed output witness',lambda q:q['definitions'].__setitem__('Fi',put(fromast(g['subst'](g['Fi'],32,33)))))
 reject('parameter binder capture',lambda q:q['proof'][gi]['args'].__setitem__(0,put(N(30))))
 reject('retained pre-alpha canonical clause',lambda q:q.__setitem__('output',put(I(A,Zp))))
 # A malformed source filter must differ as a complete formula.
 wrong_filter=g['subst'](g['Fi'],28,30)
 assert wrong_filter!=g['Fi']
 reject('replaced source App with parameter App',lambda q:q['definitions'].__setitem__('Fi',put(fromast(wrong_filter))))
 # Bypass successful-parent cache to demonstrate rejection by the native verifier itself.
 bad=copy.deepcopy(P['filter']);bad['templates'][-1]['disequalities'].pop(0)
 try:replay(bad)
 except(AssertionError,KeyError,IndexError,TypeError,ValueError):negative.append('actual filter native guard deleted')
 else:raise AssertionError('bad native parent accepted')
 report.update(status='COMPLETE_OUTPUT_GAMMA'+str(INDEX)+'_LINKED_NATIVE_PASS_PENDING_INDEPENDENT_REVIEW',certificate_sha256=hashlib.sha256(raw).hexdigest(),export=cert['export'],bytes=len(raw),serialized_terms=len(terms),working_terms=len(ts),linked_rows=len(rows),native_parents=native,parent_pins=HASHES,source_pins=sourcepins,source_positions=positions,negative_controls=negative,closed_GEN_labels=[33,32,33,32,31,30],all_linked_rows_reached=len(rows),seconds=time.monotonic()-START,aggregate_production_seconds=prior_seconds+time.monotonic()-START,scope=cert['scope'])
except(AssertionError,RecursionError,MemoryError)as err:
 report.update(status='BOUNDED_STOP_NOT_ACCEPTED',error_type=type(err).__name__,error=str(err),trace=[(f.name,f.lineno)for f in traceback.extract_tb(err.__traceback__)[-5:]],seconds=time.monotonic()-START,candidate_saved=OUT.exists())
assert prior_seconds+time.monotonic()-START<25
with REC.open('x',encoding='utf-8')as f:json.dump(report,f,indent=2);f.write('\n')
print(json.dumps({k:v for k,v in report.items()if k not in ['native_parents','parent_pins']},indent=2))

