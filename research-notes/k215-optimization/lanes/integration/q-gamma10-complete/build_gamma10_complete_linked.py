"""Complete exact Gamma10 consumer with replayed finite native parents."""
from pathlib import Path
from functools import lru_cache
from datetime import datetime,timezone
import ast,copy,hashlib,json,time,traceback
from gamma10_staged_common import setup,HERE,W,E,K,M
START=time.monotonic();QM=W/'lanes/q-machine/viable-alternative'
OUT=HERE/'native-gamma10-complete-linked-certificate.json';REC=HERE/'complete-generation.json'
assert not OUT.exists()and not REC.exists()
PINS={
 'outer':(HERE/'native-gamma10-outer-certificate.json','9919d56d8eb7f09f1de585e7e5850cbb81373e28fff5fa4fea772f03a8ea563b'),
 'second':(HERE/'native-gamma10-second-certificate.json','6d170c596b97372386707ce6398921475e12a8f1ae213853c687c0042bc11c29'),
 'witness':(HERE/'native-gamma10-witness-certificate.json','4e6d786fb24df8865575e6906c677472586a439fe1d0518234e69f656dd108e2'),
 'member':(HERE/'native-gamma10-member-certificate.json','5aac4c994d06fb7828761afab5d6bee06886695739ac0f9dd1c353c27d561407'),
 'out_forward':(W/'lanes/integration/q-gamma8-complete/native-gamma8-out_forward-certificate.json','69bc35d069faad70e0098c4ceba01a26bba50e83f3505a20e8bae52cd88e9b60'),
 'out_reverse':(W/'lanes/integration/q-gamma8-complete/native-gamma8-out_reverse-certificate.json','a5eaadc75df3f36f75bc033fe843ff788a8c96884a040b4b953e4f96e9294d14'),
 'source_forward':(W/'lanes/integration/q-gamma8-complete/native-gamma8-source_forward-certificate.json','fe463734bbabdd3095e13d7d14908d5e8584b622496b4c82c4eb5a0cf8d2f6c8'),
 'source_reverse':(W/'lanes/integration/q-gamma8-complete/native-gamma8-source_reverse-certificate.json','de9d55042acbde0f00352866084cdf7a2d3d34814cef3671f08d6bb88489155e'),
 'exists_forward':(HERE/'native-gamma10-exists_forward-certificate.json','99752723759fde7b191257df2701855b17c5c5293c19a7767d0fc2a5f2f90dc1'),
 'exists_reverse':(HERE/'native-gamma10-exists_reverse-certificate.json','87b56154a909ef3d386a881aa00f472da39996ed6ea6c5b93654be611caec570'),
 'second_well':(W/'lanes/integration/q-gamma2-complete/native-gamma2-second_well-certificate.json','065db483424f0429429b064492e6bf85256c0c898cfead71dbe12d1a1899bd78'),
 'output_well':(W/'lanes/integration/q-gamma2-complete/native-gamma2-output_well-certificate.json','e6325ebd26047f79c88d5fc886314a6e3c0ac9033fe7b0f5cc3aeb1b8301ffff'),
 'first_well':(E/'native-canonical-u-input-p-gamma01-parameter-well-certificate.json','3a4b63abe90d905b1e22065bd956d9ad968142dd45959f5b1f9e178ec386a375'),
 'domain':(QM/'native-domain-probe-schema-certificate.json','c4fbb57fa9b71ffa67c8c3b942244719b98b399e94402b8232c924db84950089'),
 'ops':(K/'native-neighborhood-probe-change-certificate.json','65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c')}
prior=1.0+sum(json.loads(p.read_bytes())['seconds']for p in HERE.glob('*-generation.json'))
report={'utc':datetime.now(timezone.utc).isoformat(),'producer_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'setup_sha256':hashlib.sha256((HERE/'gamma10_staged_common.py').read_bytes()).hexdigest(),'prior_production_seconds':prior}
try:
 g=setup(START);P={};HASHES={};FILES={}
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
 D={k:fromast(g[k])for k in g['definition_names']};globals().update(D)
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
 EXPECT={'outer':I(G0,G1),'second':I(S0,S1),'witness':I(C0,C1),'second_well':I(WB1,WB0),'output_well':I(W0,W1),'member':I(F0,Fa),'out_forward':I(AO0,AO1),'out_reverse':I(AO1,AO0),'source_forward':I(AS0,AS1),'source_reverse':I(AS1,AS0),'exists_forward':I(EX0,EX1),'exists_reverse':I(EX1,EX0),'first_well':I(WA1,WA0)}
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
 # Reconstruct the full iff from separately proved formula conversions.
 # The neighborhood factor is literally identical after the member alignment.
 assert NB0==NB1
 rhs_forward=compose(left_and(use('source_forward'),AND(NB0,EX0)),right_and(AS1,right_and(NB0,use('exists_forward'))))
 rhs_reverse=compose(left_and(use('source_reverse'),AND(NB0,EX1)),right_and(AS0,right_and(NB0,use('exists_reverse'))))
 assert rows[rhs_forward]['formula']==I(RH0,RH1)and rows[rhs_reverse]['formula']==I(RH1,RH0)
 forward_half=change_imp(use('out_reverse'),rhs_forward)
 reverse_half=change_imp(rhs_reverse,use('out_forward'))
 assert rows[forward_half]['formula']==I(I(AO0,RH0),I(AO1,RH1))
 assert rows[reverse_half]['formula']==I(I(RH0,AO0),I(RH1,AO1))
 matrix=compose(left_and(forward_half,I(RH0,AO0)),right_and(I(AO1,RH1),reverse_half))
 assert rows[matrix]['formula']==I(B0,B1)
 member_domain35=domain(35,36,41);member_domain34=domain(34,35,40)
 assert rows[member_domain35]['formula']==I(fe35,fd35)and rows[member_domain34]['formula']==I(fe34,fd34)
 aligned=lift(34,change_imp(member_domain34,lift(35,change_imp(member_domain35,matrix))))
 assert rows[aligned]['formula']==I(Fa,F1)
 filter_proof=compose(use('member'),aligned)
 assert rows[filter_proof]['formula']==I(F0,F1)
 drp=domain(32,38,33);dsp=domain(33,39,34)
 assert rows[drp]['formula']==I(dr,er)and rows[dsp]['formula']==I(ds,es)
 supp=exlift(33,left_and(dsp,wf0))
 innerdom=exlift(32,compose(left_and(drp,EX(33,AND(ds,wf0))),right_and(er,supp)))
 assert rows[innerdom]['formula']==I(C1,C2)
 wf=compose(left_and(use('output_well'),F0),right_and(W1,filter_proof))
 assert rows[wf]['formula']==I(wf0,wf1)
 field=exlift(32,right_and(er,exlift(33,right_and(es,wf))))
 assert rows[field]['formula']==I(C2,C3)
 inner=compose(compose(use('witness'),innerdom),field)
 assert rows[inner]['formula']==I(C0,C3)
 # Both Well conditions appear in negative position, independently.
 second_condition=change_imp(use('second_well'),inner)
 assert rows[second_condition]['formula']==I(I(WB0,C0),I(WB1,C3))
 pd31=domain(31,32,37);pd30=domain(30,31,36)
 assert rows[pd31]['formula']==I(e31,d31)and rows[pd30]['formula']==I(e30,d30)
 second=lift(30,change_imp(pd30,lift(31,change_imp(pd31,second_condition))))
 assert rows[second]['formula']==I(S1,S3)
 second=compose(use('second'),second)
 assert rows[second]['formula']==I(S0,S3)
 first_condition=change_imp(use('first_well'),second)
 pd29=domain(29,30,35);pd28=domain(28,29,34)
 assert rows[pd29]['formula']==I(e29,d29)and rows[pd28]['formula']==I(e28,d28)
 params=lift(28,change_imp(pd28,lift(29,change_imp(pd29,first_condition))))
 assert rows[params]['formula']==I(G1,ULT)
 final=compose(use('outer'),params);assert rows[final]['formula']==I(G0,ULT)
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
 sourcepins={k:g[v]for k,v in [('canonical_X0','XPIN'),('intermediate_U','UPIN'),('field_intake','DPIN')]}
 positions={'clause_index':10,'original_gamma10':8048,'target_gamma10':1806,'original_p0':8078,'target_p0':1836,'whole_p0_substitution':[31,26]}
 cert={'format':'complete-canonical-input-p-gamma10-linked-v1','export':'canonicalInputPGamma10ToIntermediate','terms':terms,'parent_pins':HASHES,'parent_files':FILES,'source_pins':sourcepins,'source_positions':positions,'definitions':{k:put(v)for k,v in D.items()},'proof':serial,'endpoint':final,'output':put(I(G0,ULT)),'scope':'Complete exact Gamma10 with two independent input-Well conditions, same output witnesses32/33 and full neighborhood and existential common x,z-edge filter. No whole P0/P/U/X0, literal-machine or kernel theorem.'}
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
  assert c['endpoint']==len(result)-1 and im(c['output'])==result[-1]==I(G0,ULT)
  assert{p for p,n in uses}==set(PINS)and gens==[35,34,33,32,33,32,31,30,29,28]
  return result
 raw=(json.dumps(cert,separators=(',',':'))+'\n').encode();assert len(raw)<3*1048576 and len(terms)<50000
 with OUT.open('xb')as f:f.write(raw)
 saved=json.loads(OUT.read_bytes());check(saved);negative=[]
 def reject(name,edit):
  bad=copy.deepcopy(saved);edit(bad)
  try:check(bad)
  except(AssertionError,KeyError,IndexError,TypeError,ValueError):negative.append(name)
  else:raise AssertionError(('corruption accepted',name))
 reject('forged native parent',lambda c:c['parent_pins'].__setitem__('exists_forward','0'*64))
 reject('unproved substitution',lambda c:c['proof'][0].__setitem__('rule','SUBST'))
 mi=next(j for j,r in enumerate(serial)if r['rule']=='MP');gi=next(j for j,r in enumerate(serial)if r['rule']=='GEN')
 reject('future MP',lambda c:c['proof'][mi]['args'].__setitem__(0,mi))
 reject('future GEN',lambda c:c['proof'][gi]['args'].__setitem__(1,gi))
 reject('unconditional target',lambda c:c.__setitem__('output',c['definitions']['ULT']))
 reject('wrong second Well',lambda c:c['definitions'].__setitem__('WB1',c['definitions']['WA1']))
 reject('lost neighborhood factor',lambda c:c['definitions'].__setitem__('NB1',c['definitions']['EX1']))
 ej=next(j for j,r in enumerate(serial)if r.get('parent')=='exists_forward')
 reject('reversed existential supplier',lambda c:c['proof'][ej].update(parent='exists_reverse',export=NAMES['exists_reverse']))

 bad=copy.deepcopy(P['exists_forward']);bad['templates'][-1]['disequalities'].pop(0)
 try:replay(bad)
 except(AssertionError,KeyError,IndexError,TypeError,ValueError):negative.append('actual native existential guard deleted')
 else:raise AssertionError('native guard corruption accepted')
 report.update(status='COMPLETE_GAMMA10_LINKED_NATIVE_PASS_PENDING_INDEPENDENT_REVIEW',certificate_sha256=hashlib.sha256(raw).hexdigest(),export=cert['export'],bytes=len(raw),serialized_terms=len(terms),working_terms=len(ts),linked_rows=len(rows),native_parents=native,parent_pins=HASHES,source_pins=sourcepins,source_positions=positions,negative_controls=negative,closed_GEN_labels=[35,34,33,32,33,32,31,30,29,28],seconds=time.monotonic()-START,aggregate_production_seconds=prior+time.monotonic()-START,scope=cert['scope'],filter_roles=g['filter_roles'])
except(AssertionError,RecursionError,MemoryError)as err:
 report.update(status='BOUNDED_STOP_NOT_ACCEPTED',error_type=type(err).__name__,error=str(err),trace=[(f.name,f.lineno)for f in traceback.extract_tb(err.__traceback__)[-5:]],seconds=time.monotonic()-START,candidate_saved=OUT.exists())
assert prior+time.monotonic()-START<25
with REC.open('x',encoding='utf-8')as f:json.dump(report,f,indent=2);f.write('\n')
print(json.dumps({k:v for k,v in report.items()if k not in['native_parents','parent_pins']},indent=2))
