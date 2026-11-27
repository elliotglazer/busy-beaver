"""Exact reverse output-P Gamma7 consumer with fresh, replayed native parents."""
from pathlib import Path
from functools import lru_cache
from datetime import datetime,timezone
import ast,copy,hashlib,json,time,traceback
from source import source,HERE,W,E,K,M
START=time.monotonic();QM=W/'lanes/q-machine/viable-alternative'
OUT=HERE/'native-output-gamma7-complete-linked-certificate.json';REC=HERE/'complete-generation.json'
assert not OUT.exists()and not REC.exists()
FRESH_PINS={'outer': '7eba9825518881d7e07f2052ddf522f96ee688673cfdfc5b3de545035f039a24', 'witness': 'af4dff4a6431117565ece54c232e71e441cb50c519916fe2e8877ad97fd874f6', 'filter': 'f72a4f0107add4889d04578111e17b0c080b66f9f5cc2043bd25da379627389c'}
REUSED_PINS={'first_well':'6eb588042d36131086c992af5084fb110b512c8b63b5f5e3472e33b37ced67a7','output_well':'ad7850ed06a1ef299fe8a83d5cade302a6dc32e81d4fda43b1e3c40171d829e0'}
PINS={k:(HERE/('native-output-gamma7-'+k+'-certificate.json'),v)for k,v in FRESH_PINS.items()}
PINS.update(first_well=(W/'lanes/integration/q-output-p-gamma8/native-output-gamma8-first_well-certificate.json',REUSED_PINS['first_well']),output_well=(W/'lanes/integration/q-output-p-gamma0/native-output-gamma0-output_well-certificate.json',REUSED_PINS['output_well']))
PINS.update(domain=(QM/'native-domain-probe-schema-certificate.json','c4fbb57fa9b71ffa67c8c3b942244719b98b399e94402b8232c924db84950089'),ops=(K/'native-neighborhood-probe-change-certificate.json','65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c'))
prior=1.0+json.loads((HERE/'source-preflight.json').read_bytes())['seconds']+json.loads((HERE/'reuse-preflight.json').read_text())['seconds']+sum(json.loads(p.read_bytes())['seconds']for p in HERE.glob('*-generation.json'))
report={'utc':datetime.now(timezone.utc).isoformat(),'producer_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'setup_sha256':hashlib.sha256((HERE/'source.py').read_bytes()).hexdigest(),'prior_production_seconds':prior}
try:
 defs,meta=source();P={};HASHES={};FILES={}
 for key,(path,pin)in PINS.items():
  raw=path.read_bytes();assert len(raw)<3*1048576 and hashlib.sha256(raw).hexdigest()==pin
  P[key]=json.loads(raw);assert len(P[key]['terms'])<50000
  HASHES[key]=pin;FILES[key]=str(path.relative_to(W)).replace('\\','/')
 ts=[];pool={}
 def mk(*a):
  if a not in pool:assert len(ts)<50000;pool[a]=len(ts);ts.append(a)
  return pool[a]
 N=lambda n:mk('NUM',n);I=lambda a,b:mk('I',a,b);Q=lambda n,a:mk('Q',N(n),a);F=N(1)
 NEG=lambda a:I(a,F);AND=lambda a,b:NEG(I(a,NEG(b)));EX=lambda n,a:NEG(Q(n,NEG(a)))
 @lru_cache(None)
 def fromast(a):
  if a[0]=='F':return F
  if a[0]in('R','E'):return mk(a[0],N(a[1]),N(a[2]))
  if a[0]=='I':return I(fromast(a[1]),fromast(a[2]))
  assert a[0]=='Q';return Q(a[1],fromast(a[2]))
 D={k:fromast(v)for k,v in defs.items()};globals().update(D)
 def imp(j):assert ts[j][0]=='I';return ts[j][1:]
 checker=M/'check-native-library-q218.py';assert hashlib.sha256(checker.read_bytes()).hexdigest()=='b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750'
 body=[]
 for st in ast.parse(checker.read_text()).body:
  if isinstance(st,ast.Assign)and isinstance(st.targets[0],ast.Tuple):break
  body.append(st)
 env={'__file__':str(checker)};exec(compile(ast.Module(body=body,type_ignores=[]),str(checker),'exec'),env);replay=env['ns']['replay']
 proved={};native=[]
 for key,c in P.items():
  assert c['source_pin']=='70cfd2c7fb18e49ac47d0e2ce9b578f4d3ef69943a8bad1efd72d167cea5ddfd'
  if key not in('domain','ops'):assert c['templates'][:97]==P['ops']['templates']and c['terms'][:len(P['ops']['terms'])]==P['ops']['terms']
  tick=time.monotonic();done,sz,dp,ct=replay(c);assert not ct.get('CODE_ALIAS_R00',0);proved[key]=done
  native.append({'parent':key,'sha256':HASHES[key],'templates':len(done),'seconds':time.monotonic()-tick})
  assert prior+time.monotonic()-START<23
 NAMES={k:P[k]['roots'][0]for k in P if k not in('domain','ops')}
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
 EXPECT={'outer':I(G1,G0),'witness':I(C1,C0),'filter':I(F1,F0),'first_well':I(WA0,WA1),'output_well':I(W1,W0)}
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
 # Full filter proof and output Well share the same two witnesses.
 wf=compose(left_and(use('output_well'),F1),right_and(W0,use('filter')))
 assert rows[wf]['formula']==I(wf1,wf0)
 field=exlift(32,right_and(er,exlift(33,right_and(es,wf))))
 assert rows[field]['formula']==I(C3,C2)
 drp=domain(32,33,38);dsp=domain(33,34,39)
 assert rows[drp]['formula']==I(er,dr)and rows[dsp]['formula']==I(es,ds)
 supp=exlift(33,left_and(dsp,wf0))
 innerdom=exlift(32,compose(left_and(drp,EX(33,AND(es,wf0))),right_and(dr,supp)))
 assert rows[innerdom]['formula']==I(C2,C1)
 inner=compose(compose(field,innerdom),use('witness'))
 assert rows[inner]['formula']==I(C3,C0)
 condition=change_imp(use('first_well'),inner)
 assert rows[condition]['formula']==I(I(WA1,C3),I(WA0,C0))
 pd31=domain(31,37,32);pd30=domain(30,36,31)
 assert rows[pd31]['formula']==I(d31,e31)and rows[pd30]['formula']==I(d30,e30)
 params=lift(30,change_imp(pd30,lift(31,change_imp(pd31,condition))))
 assert rows[params]['formula']==I(ULT,G1)
 final=compose(params,use('outer'));assert rows[final]['formula']==I(ULT,G0)
 terms=[];termmap={}
 @lru_cache(None)
 def put(j):
  a=ts[j];q=a if a[0]=='NUM'else(a[0],put(a[1]),put(a[2]))
  if q not in termmap:termmap[q]=len(terms);terms.append(list(q))
  return termmap[q]
 serial=[]
 for r in rows:
  rr=copy.deepcopy(r);rr['formula']=put(r['formula'])
  if r['rule']=='CALL':rr['args']=[put(v)for v in r['args']]
  if r['rule']=='GEN':rr['args'][0]=put(r['args'][0])
  serial.append(rr)
 sourcepins={k:meta[v]for k,v in [('canonical_X0','canonical_X0_pin'),('intermediate_U','source_U_pin'),('field_intake','field_intake_pin'),('output_p_intake','intake_sha256')]}
 positions=meta['source_positions']
 cert={'format':'complete-canonical-output-p-gamma7-linked-v1','export':'intermediateOutputPGamma7ToCanonical','terms':terms,'parent_pins':HASHES,'parent_files':FILES,'source_pins':sourcepins,'source_positions':positions,'definitions':{k:put(v)for k,v in D.items()},'proof':serial,'endpoint':final,'output':put(I(ULT,G0)),'meaning':'Exact output-P clause2508 -> S(canonical8877,33,28). Preserves App(source28,x,y) AND App(parameter30,y,y); all Well guards and shared output witnesses32/33 retained.','scope':'Complete exact output-P Gamma7 implication only. No whole P0/P/U/X0, intended-theory calibration, literal-machine or kernel theorem.'}
 def importer(c):
  @lru_cache(None)
  def go(j):
   a=c['terms'][j];return mk(*a)if a[0]=='NUM'else mk(a[0],go(a[1]),go(a[2]))
  return go
 def check(c):
  assert c['format']==cert['format']and c['export']==cert['export']and c['parent_pins']==HASHES and c['parent_files']==FILES
  assert c['source_pins']==sourcepins and c['source_positions']==positions
  assert len(c['terms'])<50000 and len({tuple(t)for t in c['terms']})==len(c['terms'])
  for j,t in enumerate(c['terms']):
   if t[0]=='NUM':assert len(t)==2 and type(t[1])is int and t[1]>=0
   else:assert t[0]in('I','Q','R','E')and all(type(x)is int and 0<=x<j for x in t[1:])
  im=importer(c);assert{k:im(v)for k,v in c['definitions'].items()}==D
  result=[];uses=[];gens=[]
  for j,r in enumerate(c['proof']):
   if r['rule']=='CALL':
    assert all(type(a)is int and 0<=a<len(c['terms'])for a in r['args'])
    v=formula(r['parent'],r['export'],[im(a)for a in r['args']]);uses.append((r['parent'],r['export']))
   elif r['rule']=='MP':
    a,b=r['args'];assert type(a)is type(b)is int and 0<=a<j and 0<=b<j;x,v=imp(result[a]);assert x==result[b]
   else:
    assert r['rule']=='GEN';z,a=r['args'];assert type(a)is int and 0<=a<j and ts[im(z)][0]=='NUM';v=mk('Q',im(z),result[a]);gens.append(ts[im(z)][1])
   assert v==im(r['formula']);result.append(v)
  assert c['endpoint']==len(result)-1 and im(c['output'])==result[-1]==I(ULT,G0)
  assert{p for p,n in uses}==set(PINS)and gens==[33,32,33,32,31,30]
  reached=set();todo=[c['endpoint']]
  while todo:
   j=todo.pop()
   if j in reached:continue
   reached.add(j);r=c['proof'][j]
   if r['rule']=='MP':todo.extend(r['args'])
   if r['rule']=='GEN':todo.append(r['args'][1])
  assert reached==set(range(len(result)))
  assert {c['proof'][j]['parent']for j in reached if c['proof'][j]['rule']=='CALL'}==set(PINS)
  return result
 raw=(json.dumps(cert,separators=(',',':'))+'\n').encode();assert len(raw)<3*1048576 and len(terms)<50000
 saved=json.loads(raw);check(saved);negative=[]
 # Trace the actual proved native exports used by the reachable consumer.
 native_seen=set();primitive_counts={};todo=[]
 for row in saved['proof']:
  if row['rule']=='CALL':
   k,nm=row['parent'],row['export'];todo.append((k,nm,proved[k][nm]['endpoint']))
 while todo:
  k,nm,j=todo.pop()
  if (k,nm,j)in native_seen:continue
  native_seen.add((k,nm,j));rr=proved[k][nm]['proof'][j];rule,args=rr['rule'],rr['args']
  if rule=='CALL':todo.append((k,args[0],proved[k][args[0]]['endpoint']))
  elif rule=='MP':todo.extend((k,nm,x)for x in args)
  elif rule=='GEN':todo.append((k,nm,args[1]))
  else:primitive_counts[rule]=primitive_counts.get(rule,0)+1
 assert set(primitive_counts)<={'R8','H1','H2','H3','H4','H5','H6','SYM','GATE_Q218'}
 def reject(name,edit):
  bad=copy.deepcopy(saved);edit(bad)
  try:check(bad)
  except(AssertionError,KeyError,IndexError,TypeError,ValueError):negative.append(name)
  else:raise AssertionError(('corruption accepted',name))
 reject('forged native parent',lambda c:c['parent_pins'].__setitem__('filter','0'*64))
 reject('unproved substitution',lambda c:c['proof'][0].__setitem__('rule','SUBST'))
 mi=next(j for j,r in enumerate(serial)if r['rule']=='MP');gi=next(j for j,r in enumerate(serial)if r['rule']=='GEN')
 reject('future MP',lambda c:c['proof'][mi]['args'].__setitem__(0,mi))
 reject('future GEN',lambda c:c['proof'][gi]['args'].__setitem__(1,gi))
 reject('unconditional target',lambda c:c.__setitem__('output',c['definitions']['G0']))
 reject('missing full diagonal filter',lambda c:c['definitions'].__setitem__('F1',c['definitions']['W1']))
 reject('source-only endpoint',lambda c:c.__setitem__('output',c['definitions']['ULT']))
 def reverse_endpoint(q):
  t=['I',q['definitions']['G0'],q['definitions']['ULT']]
  if t not in q['terms']:q['terms'].append(t)
  q['output']=q['terms'].index(t)
 reject('reversed implication endpoint',reverse_endpoint)
 reject('wrong source clause',lambda c:c['source_positions'].__setitem__('clause_index',0))
 reject('wrong parameter Well',lambda c:c['definitions'].__setitem__('WA1',c['definitions']['W1']))
 bad=copy.deepcopy(P['filter']);bad['templates'][-1]['disequalities'].pop(0)
 try:replay(bad)
 except(AssertionError,KeyError,IndexError,TypeError,ValueError):negative.append('actual native filter guard deleted')
 else:raise AssertionError('native guard corruption accepted')
 with OUT.open('xb')as f:f.write(raw)
 report.update(reachable_native_rows=len(native_seen),reachable_native_primitives=primitive_counts,reused_parent_count=len(REUSED_PINS),fresh_parent_count=len(FRESH_PINS),reachable_linked_rows=len(saved['proof']),status='COMPLETE_OUTPUT_GAMMA7_LINKED_NATIVE_PASS_PENDING_INDEPENDENT_REVIEW',certificate_sha256=hashlib.sha256(raw).hexdigest(),export=cert['export'],bytes=len(raw),serialized_terms=len(terms),working_terms=len(ts),linked_rows=len(rows),native_parents=native,parent_pins=HASHES,source_pins=sourcepins,source_positions=positions,negative_controls=negative,closed_GEN_labels=[33,32,33,32,31,30],seconds=time.monotonic()-START,aggregate_production_seconds=prior+time.monotonic()-START,scope=cert['scope'],filter_roles=meta['filter_roles'])
except(AssertionError,RecursionError,MemoryError)as err:
 report.update(status='BOUNDED_STOP_NOT_ACCEPTED',error_type=type(err).__name__,error=str(err),trace=[(f.name,f.lineno)for f in traceback.extract_tb(err.__traceback__)[-5:]],seconds=time.monotonic()-START,candidate_saved=OUT.exists())
assert prior+time.monotonic()-START<25
with REC.open('x',encoding='utf-8')as f:json.dump(report,f,indent=2);f.write('\n')
print(json.dumps({k:v for k,v in report.items()if k not in['native_parents','parent_pins']},indent=2))
