"""Paid output-side whole-U implication; canonical input fields stay literal."""
from pathlib import Path
from functools import lru_cache
from collections import Counter
from datetime import datetime,timezone
import copy,hashlib,json,time,traceback
from source import HERE,W,ENGINE_PIN,INTAKE_PIN,engine_module,source,sha
START=time.monotonic();PRIOR=1+json.loads((HERE/'source-preflight.json').read_bytes())['seconds']
OUT=HERE/'native-whole-u-output-stage-linked-certificate.json';REC=HERE/'generation.json';assert not OUT.exists()and not REC.exists()
report={'utc':datetime.now(timezone.utc).isoformat(),'producer_sha256':sha(Path(__file__)),'source_script_sha256':sha(HERE/'source.py'),'prior_seconds':PRIOR,'engine_sha256':ENGINE_PIN}
def cap():assert PRIOR+time.monotonic()-START<24.5,'aggregate bounded stage cap'
def run():
 ns=engine_module();g=ns['source_context']();eng=ns['Engine'](g,start=START,limit=23-PRIOR)
 defs,old,new,wrap=source(g);ts=g['ts'];mk=g['mk'];N=g['N'];I=g['I'];Q=g['Q'];F=g['F'];AND=g['AND'];EX=g['EX'];NEG=g['neg'];imp=g['unpack']
 E='lanes/equality-seed/full-q-n-calculus/';K='lanes/k-schema/viable-alternative/';QM='lanes/q-machine/viable-alternative/'
 PARENTS={
 'output_p':('lanes/integration/q-output-p-complete/native-canonical-output-p-complete-linked-certificate.json','37c36dabfbbfeec351dd5f11a6cf00290e44c1c79ef5ccccf68fa6e23d196097','intermediateOutputPToCanonical'),
 'output_well':(E+'native-canonical-u-output-well-certificate.json','eb2603618c3806800f14441f0e35c79081c39ae4d1be3daec0e8409704bc29cb','intermediateUOutputWellToCanonicalC1OutputWell'),
 'union':(E+'native-canonical-u-union-certificate.json','4f2242beb17eeee313600b7d87a9b8e4ea057bad766a9efe2db96d7ba418c1d7','intermediateUUnionToCanonicalC1Union'),
 'domains':(E+'native-canonical-u-four-domain-arrows-certificate.json','d351c71ffa9284031520e3801c45c9e21d50dab69a8b1865bc78304cb41a3148',None),
 'ops':(K+'native-neighborhood-probe-change-certificate.json','65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c',None)}
 PINS={k:v[1]for k,v in PARENTS.items()};FILES={k:v[0]for k,v in PARENTS.items()}
 DPINS={'domain':'c4fbb57fa9b71ffa67c8c3b942244719b98b399e94402b8232c924db84950089','ops':PINS['ops']}
 DFILES={'domain':QM+'native-domain-probe-schema-certificate.json','ops':FILES['ops']}
 DSPECS=[('input_row29',29,30,25,new[0],old[0]),('input_support30',30,31,26,new[1],old[1]),('output_row31',31,27,32,old[4],new[4]),('output_support32',32,28,33,old[5],new[5])]
 dc=eng.read(FILES['domains'],PINS['domains']);dtime=[]
 def domains_check(c):
  assert c['format']=='exact-canonical-u-four-domain-arrows-v1'and c['parent_pins']==DPINS
  assert c['source_U_pin']==g['SOURCE']['whole_u'][1]and c['canonical_X0_pin']==g['SOURCE']['canonical'][1]
  cm=g['load_dag'](c);d=c['definitions'];assert set(d)=={'AlignedIntermediateU','CanonicalC1U9325','old_fields','canonical_fields'}
  assert cm[d['AlignedIntermediateU']]==g['old']and cm[d['CanonicalC1U9325']]==g['new']
  assert[cm[j]for j in d['old_fields']]==old and[cm[j]for j in d['canonical_fields']]==new
  assert len(c['proofs'])==4;out={};reach={}
  for p,spec in zip(c['proofs'],DSPECS):
   name,row,before,after,a,b=spec
   assert (p['name'],p['row'],p['probe_from'],p['probe_to'])==(name,row,before,after)
   values=[];edges=[];used=set()
   for j,r in enumerate(p['proof']):
    args=r['args']
    if r['rule']=='CALL':
     key=r['parent'];assert (key,r['export'])in{('ops','composition'),('domain','domainFreshToProbe2'),('domain','domainProbe2ToFresh')}
     v=eng.call(DFILES[key],DPINS[key],r['export'],tuple(cm[x]for x in args));edges.append([]);used.add(key)
    else:
     assert r['rule']=='MP'and len(args)==2 and all(type(x)is int and 0<=x<j for x in args)
     x,v=imp(values[args[0]]);assert x==values[args[1]];edges.append(args)
    assert v==cm[r['formula']];values.append(v)
   assert len(values)==5 and p['endpoint']==4 and cm[p['output']]==values[-1]==I(a,b)and used==set(DPINS)
   reached=set();todo=[4]
   while todo:
    j=todo.pop()
    if j not in reached:reached.add(j);todo.extend(edges[j])
   assert reached==set(range(5));out[name]=values[-1];reach[name]=5
  return out,reach
 tick=time.monotonic();domain_outputs,domain_reach=domains_check(dc);dtime.append(time.monotonic()-tick);cap()
 ALLOWED={k:{p[2]}for k,p in PARENTS.items()if p[2]};ALLOWED.update(domains={'output_row31','output_support32'},ops={'composition','k','nativeS','distribution'})
 def formula(k,n,args):
  assert k in PARENTS and n in ALLOWED[k]
  if k=='domains':assert not args;return domain_outputs[n]
  return eng.call(FILES[k],PINS[k],n,tuple(args))
 rows=[]
 def add(rule,args,f,**kw):rows.append({'rule':rule,'args':list(args),'formula':f,**kw});return len(rows)-1
 def call(k,n,args):return add('CALL',args,formula(k,n,args),parent=k,export=n)
 def use(k):return call(k,PARENTS[k][2],[])
 def mp(a,b):x,y=imp(rows[a]['formula']);assert x==rows[b]['formula'];return add('MP',[a,b],y)
 def compose(a,b):x,y=imp(rows[a]['formula']);yy,z=imp(rows[b]['formula']);assert y==yy;return mp(mp(call('ops','composition',[x,y,z]),a),b)
 def under(d,a):x,y=imp(rows[a]['formula']);p=mp(call('ops','k',[I(x,y),d]),a);return mp(call('ops','nativeS',[d,x,y]),p)
 def lift(z,a):x,y=imp(rows[a]['formula']);p=add('GEN',[N(z),a],Q(z,rows[a]['formula']));return mp(call('ops','distribution',[x,y,N(z)]),p)
 def contrap(a):x,y=imp(rows[a]['formula']);return mp(call('ops','composition',[x,y,F]),a)
 def left_and(a,b):x,y=imp(rows[a]['formula']);return contrap(mp(call('ops','composition',[x,y,NEG(b)]),a))
 def right_and(a,b):return contrap(under(a,contrap(b)))
 def exlift(z,a):return contrap(lift(z,contrap(a)))
 # Actual recursive output-P replay occurs here. Input-P is never a proof parent.
 p=use('output_p');w=use('output_well');u=use('union')
 assert rows[p]['formula']==I(old[7],new[7])and rows[w]['formula']==I(old[6],new[6])and rows[u]['formula']==I(old[8],new[8])
 last=compose(left_and(p,old[8]),right_and(new[7],u))
 payload=compose(left_and(w,AND(old[7],old[8])),right_and(new[6],last))
 assert rows[payload]['formula']==I(defs['OldOutputPayload'],defs['CanonicalOutputPayload'])
 dr=call('domains','output_row31',[]);ds=call('domains','output_support32',[])
 support=exlift(32,compose(left_and(ds,defs['OldOutputPayload']),right_and(new[5],payload)))
 output=exlift(31,compose(left_and(dr,EX(32,AND(old[5],defs['OldOutputPayload']))),right_and(new[4],support)))
 assert rows[output]['formula']==I(defs['OldExistentialOutput'],defs['CanonicalExistentialOutput'])
 matrix=under(new[2],under(new[3],output));inner=lift(30,under(new[1],matrix));final=lift(29,under(new[0],inner))
 TARGET=I(defs['HybridCanonicalInputsIntermediateOutputs'],defs['CanonicalU9325']);assert rows[final]['formula']==TARGET;cap()
 terms=[];pool={}
 @lru_cache(None)
 def put(j):
  t=ts[j];a=t if t[0]=='NUM'else(t[0],put(t[1]),put(t[2]))
  if a not in pool:assert len(terms)<50000;pool[a]=len(terms);terms.append(list(a))
  return pool[a]
 serial=[]
 for r in rows:
  rr=copy.deepcopy(r);rr['formula']=put(r['formula'])
  if r['rule']=='CALL':rr['args']=[put(j)for j in r['args']]
  if r['rule']=='GEN':rr['args'][0]=put(r['args'][0])
  serial.append(rr)
 sourcepins={k:g['SOURCE'][v][1]for k,v in [('canonical_X0','canonical'),('intermediate_U','whole_u'),('field_packet','fields')]};sourcepins['whole_U_source_intake']=INTAKE_PIN
 positions={'canonical_C1':9457,'canonical_U':9325,'canonical_input_fields':[723,728,3209,8084],'intermediate_output_fields_in_domain_packet':[1845,1848,1863,2923,2951],'canonical_output_fields':[1006,1011,4246,9292,9301],'shared_output_binders':[31,32],'unchanged_input_binders':[29,30]}
 cert={'format':'exact-whole-u-output-stage-linked-v1','export':'canonicalInputsIntermediateOutputsUToCanonicalU','terms':terms,'parent_files':FILES,'parent_pins':PINS,'parent_exports':{k:sorted(v)for k,v in ALLOWED.items()},'source_pins':sourcepins,'source_positions':positions,'definitions':{k:put(v)for k,v in defs.items()},'proof':serial,'endpoint':final,'output':put(TARGET),'scope':'Only hybrid U with canonical first four fields and intermediate last five fields implies literal canonical U9325. No original intermediate-U/input-stage proof, full C1/X0, theory, machine or kernel claim.'}
 def check(c):
  assert c['format']==cert['format']and c['export']==cert['export']and c['parent_files']==FILES and c['parent_pins']==PINS and c['parent_exports']==cert['parent_exports']
  assert c['source_pins']==sourcepins and c['source_positions']==positions
  assert len(c['terms'])<50000 and len({tuple(t)for t in c['terms']})==len(c['terms'])and not any(t[0]=='VAR'for t in c['terms'])
  cm=g['load_dag'](c);assert{k:cm[j]for k,j in c['definitions'].items()}==defs
  values=[];edges=[];calls={};gens=[]
  for j,r in enumerate(c['proof']):
   a=r['args']
   if r['rule']=='CALL':v=formula(r['parent'],r['export'],[cm[x]for x in a]);edges.append([]);calls[j]=(r['parent'],r['export'])
   elif r['rule']=='MP':
    assert len(a)==2 and all(type(x)is int and 0<=x<j for x in a);x,v=imp(values[a[0]]);assert x==values[a[1]];edges.append(a)
   else:
    assert r['rule']=='GEN'and len(a)==2;z,p=a;assert type(p)is int and 0<=p<j and ts[cm[z]][0]=='NUM';v=mk('Q',cm[z],values[p]);edges.append([p]);gens.append(ts[cm[z]][1])
   assert v==cm[r['formula']];values.append(v)
  assert c['endpoint']==len(values)-1 and cm[c['output']]==values[-1]==TARGET and gens==[32,31,30,29]
  reached=set();todo=[c['endpoint']]
  while todo:
   j=todo.pop()
   if j not in reached:reached.add(j);todo.extend(edges[j])
  assert reached==set(range(len(values)))and{k for j,(k,n)in calls.items()if j in reached}==set(PINS)
  assert {n for j,(k,n)in calls.items()if j in reached and k=='domains'}=={'output_row31','output_support32'}
  return calls,reached
 check(cert);raw=(json.dumps(cert,separators=(',',':'))+'\n').encode();assert len(raw)<3*1048576;save=json.loads(raw);calls,reached=check(save);cap()
 # Walk actual reached proof rows, including selected names in the multi-proof domain packet.
 rootpin='stage';registry={pin:r['certificate']for pin,r in eng.cache.items()};registry[PINS['domains']]=dc;registry[rootpin]=save
 seen=set();todo=[(rootpin,None,save['endpoint'])];counts=Counter();nativecounts=Counter()
 def endpoint(pin,selector):
  c=registry[pin]
  if 'templates'in c:return eng.cache[pin]['proved'][selector]['endpoint']
  if 'proofs'in c:return next(p['endpoint']for p in c['proofs']if p['name']==selector)
  return c['endpoint']
 while todo:
  pin,selector,j=todo.pop();key=(pin,selector,j)
  if key in seen:continue
  seen.add(key)
  if len(seen)%5000==0:cap()
  c=registry[pin]
  if 'templates'in c:
   r=eng.cache[pin]['proved'][selector]['proof'][j];native=True
  elif 'proofs'in c:r=next(p['proof'][j]for p in c['proofs']if p['name']==selector);native=False
  else:r=c['proof'][j];native=False
  rule,a=r['rule'],r['args'];counts['native'if native else'linked']+=1
  if rule=='CALL':
   if native:pp=pin;sel=a[0]
   else:
    pk=r['parent'];pp=(DPINS if pin==PINS['domains']else c['parent_pins'])[pk];sel=r['export']
   cc=registry[pp];sel=sel if'templates'in cc or'proofs'in cc else None
   todo.append((pp,sel,endpoint(pp,sel)))
  elif rule=='MP':todo.extend((pin,selector,x)for x in a)
  elif rule=='GEN':todo.append((pin,selector,a[1]))
  else:assert native and rule in {'R8','H1','H2','H3','H4','H5','H6','SYM','GATE_Q218'};nativecounts[rule]+=1
 assert {pin for pin,s,j in seen if pin!='stage'}==set(registry)-{'stage'}
 negative=[]
 def reject(label,edit):
  bad=copy.deepcopy(save);edit(bad);bad['terms']=copy.deepcopy(terms)
  try:check(bad)
  except(AssertionError,KeyError,IndexError,ValueError,TypeError):negative.append(label)
  else:raise AssertionError(('accepted corruption',label))
 mi=next(j for j,r in enumerate(serial)if r['rule']=='MP');gi=next(j for j,r in enumerate(serial)if r['rule']=='GEN');dpi=next(j for j,r in enumerate(serial)if r.get('parent')=='domains')
 reject('forged output-P parent',lambda c:c['parent_pins'].__setitem__('output_p','0'*64))
 reject('unproved raw substitution',lambda c:c['proof'][0].__setitem__('rule','SUBST'))
 reject('future MP premise',lambda c:c['proof'][mi]['args'].__setitem__(0,mi))
 reject('future GEN premise',lambda c:c['proof'][gi]['args'].__setitem__(1,gi))
 reject('wrong shared support GEN',lambda c:c['proof'][gi]['args'].__setitem__(0,put(N(33))))
 reject('unconditional canonical U',lambda c:c.__setitem__('output',c['definitions']['CanonicalU9325']))
 reject('reversed stage',lambda c:c.__setitem__('output',put(I(defs['CanonicalU9325'],defs['HybridCanonicalInputsIntermediateOutputs']))))
 reject('original intermediate U overclaim',lambda c:c['definitions'].__setitem__('HybridCanonicalInputsIntermediateOutputs',c['definitions']['OriginalIntermediateU']))
 reject('canonical input P replaced',lambda c:c['definitions'].__setitem__('CanonicalInputP',put(old[3])))
 reject('union omitted from payload',lambda c:c['definitions'].__setitem__('CanonicalOutputPayload',put(AND(new[6],new[7]))))
 reject('wrong domain named export',lambda c:c['proof'][dpi].__setitem__('export','input_row29'))
 reject('wrong output witness in P',lambda c:c['definitions'].__setitem__('CanonicalOutputP',put(g['sub'](new[7],31,32))))
 # The actual multi-proof packet is checked, not an advertised output table.
 for label,edit in [('domain packet future MP',lambda c:c['proofs'][2]['proof'][2]['args'].__setitem__(0,2)),('domain packet invalid native guard',lambda c:c['proofs'][2]['proof'][1]['args'].__setitem__(1,c['proofs'][2]['proof'][1]['args'][0]))]:
  bad=copy.deepcopy(dc);edit(bad)
  try:domains_check(bad)
  except(AssertionError,KeyError,IndexError,ValueError,TypeError):negative.append(label)
  else:raise AssertionError(('accepted domain corruption',label))
 for k in ['output_well','union']:
  bad=copy.deepcopy(eng.cache[PINS[k]]['certificate']);bad['templates'][-1]['disequalities'].pop(0)
  try:eng.native_replay(bad)
  except(AssertionError,KeyError,IndexError,ValueError,TypeError):negative.append(k+' actual native guard deleted')
  else:raise AssertionError(('accepted native guard corruption',k))
 cap();assert len(negative)==16
 with OUT.open('xb')as f:f.write(raw)
 return {'status':'EXACT_WHOLE_U_OUTPUT_STAGE_NATIVE_PASS_PENDING_INDEPENDENT_REVIEW','certificate_sha256':sha(OUT),'export':cert['export'],'linked_rows':len(rows),'reachable_stage_rows':len(reached),'serialized_terms':len(save['terms']),'bytes':len(raw),'working_terms':len(ts),'parent_files':FILES,'parent_pins':PINS,'direct_parent_count':len(PINS),'selected_domain_exports':['output_row31','output_support32'],'all_four_domain_proofs_checked':domain_reach,'domain_proof_seconds':dtime[0],'recursive_metrics':eng.metrics,'replayed_files':eng.files,'native_guard_checks':eng.guard_checks,'reachable_rows':dict(counts),'reachable_native_primitives':dict(nativecounts),'reachable_certificates':len(registry)-1,'closed_GEN_labels':[32,31,30,29],'negative_controls':negative,'source_pins':sourcepins,'source_positions':positions,'scope':cert['scope']}
try:report.update(run())
except(AssertionError,KeyError,IndexError,ValueError,TypeError,RecursionError,MemoryError)as e:report.update(status='BOUNDED_STOP_NO_ACCEPTED_STAGE',error_type=type(e).__name__,error=str(e),trace=[(x.name,x.lineno)for x in traceback.extract_tb(e.__traceback__)[-6:]],candidate_saved=OUT.exists())
report['seconds']=time.monotonic()-START;report['aggregate_seconds']=PRIOR+report['seconds']
with REC.open('x',encoding='utf-8')as f:json.dump(report,f,indent=2);f.write('\n')
print(json.dumps({k:v for k,v in report.items()if k not in['recursive_metrics','replayed_files','parent_pins','parent_files']},indent=2))
if report['status']!='EXACT_WHOLE_U_OUTPUT_STAGE_NATIVE_PASS_PENDING_INDEPENDENT_REVIEW':raise SystemExit(1)