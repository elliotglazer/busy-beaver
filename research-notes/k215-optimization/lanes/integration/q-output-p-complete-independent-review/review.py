"""Independent full-source, recursively replayed complete output-P audit."""
from pathlib import Path
from functools import lru_cache
from collections import Counter
from datetime import datetime,timezone
import ast,copy,hashlib,json,time,traceback
START=time.monotonic();HERE=Path(__file__).resolve().parent;W=HERE.parents[2]
OUT=HERE/'review.json';assert not OUT.exists()
ROOT=W/'lanes/integration/q-output-p-complete/native-canonical-output-p-complete-linked-certificate.json'
ROOTPIN='37c36dabfbbfeec351dd5f11a6cf00290e44c1c79ef5ccccf68fa6e23d196097'
P0PIN='956c1621d580db7df0d903c4c3bd902b1e461d9283aec8c039ac10747d54ede0'
DOMAIN='c4fbb57fa9b71ffa67c8c3b942244719b98b399e94402b8232c924db84950089';OPS='65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c'
GAMMAS=['da472412620c6cd98e08e96f1f9965a6acc54069a521570ea6d633006813ef8e','4c9238d372d671aa42f5f218f47d65e11d22e268833c1ac74da67f4bbc48ae6e','df9f012fe4b7a6da3175c7037778d8a29637b212abd6c625b5fe5e5512f2a82b','e2cda322a846f5d60e920e3f6bae672c5a8592a78b38273d854cd05505aa8e6f','9369a1ce0906321db6c611ad7963fc6f3d005fdcb21f5ef8b638a2296d98b909','fb6c3e29747ca6fdb538132ea9754570a487e8a55c5fbc43bd3afbe38c0eb3eb','2ad20e974fb4e7835245bce3ace0283b260185d2f83e90f282eeaa98c5b4d410','6d286a5bf9c7387962b83d35a058baa3f4c8f529d18ee65080a41a6313d571ea','1ecd7228e72653c3b3c62a35f22f764f4ce7f778e88b88f87b1b828c33c3d6fc','92b7b1cbd42e523bb5da574f183facd74cb43e37a858c684ef1fd7076f4e1a27','ab50ebc1070193f964ab78868d22dc34b2e8b1560e445333ff4f0726dc77a644']
FULLPARENTS={'p0':P0PIN,'well':'ba7edf00b2e2376083f687d91f64b5340bb1daaa3978cfec3b6d5e72cd0f27c6','subset':'463b9d5704695795655e5b6c81d9b9720a1292a9e40b884592d57eff622e85fc','domain28':'96ea0fcb28183fffa52058d9681fbb008843416849cd144333f272f21d46e150','domain29':'53a364283ea205e6b5c1b0b9b2e08d3484406f2af750fe74028133ab0946dd1d','first_reverse':'aa31b9611f76fdba7f012a2f5763467a37def24d69805fa43136795319b022a7','second_reverse':'e548ec99809607e8e8d322bf950ed50369fc372fd04a60ffec8731f79fe244cd','ops':OPS}
LINKED_FORMATS={'complete-canonical-output-p-linked-v1','complete-canonical-output-p-p0-linked-v1','enclosing-output-p-domain-linked-v1'}|{f'complete-canonical-output-p-gamma{n}-linked-v1'for n in range(11)}
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
report={'utc':datetime.now(timezone.utc).isoformat(),'reviewer_sha256':sha(Path(__file__))}
def budget():assert time.monotonic()-START<24.5,'bounded independent review deadline'
def run():
 global ts,mk,num,I,Q,F,at,documents,proved,native,refs,inventory,replays
 src=W/'lanes/integration/q-canonical-output-p-intake/intake.py';assert sha(src)=='309b3cc393188cd2d3c43863f15312f134a8996010a79871dff97ec7412dff2f'
 body=[]
 for st in ast.parse(src.read_text(encoding='utf-8-sig')).body:
  if isinstance(st,ast.Assign)and any(isinstance(t,ast.Name)and t.id=='npool'for t in st.targets):break
  body.append(st)
 s={'__file__':str(src)};exec(compile(ast.Module(body=body,type_ignores=[]),str(src),'exec'),s)
 ts=s['ts'];mk=s['mk'];num=s['num'];I=s['I'];Q=s['Q'];F=s['F'];free=s['free'];sub=s['sub'];pair=s['pair'];both=s['both'];cx=s['cx'];cf=s['cf'];reader=s['reader']
 common=s['CP0'];target=s['IP0'];sources=s['iclauses'];targets=s['cclauses']
 assert common==sub(cx(9286),33,28)and target==cf(2917)and sub(common,34,29)==common and free(common)==free(target)=={1,28}
 original_ids=[8354,8386,8644,8684,8711,8745,8811,8877,9094,9200,9256];target_ids=[1957,1989,2249,2289,2327,2376,2442,2508,2725,2831,2887]
 assert sources==[cf(j)for j in target_ids]and targets==[sub(cx(j),33,28)for j in original_ids]
 clause_grammar=[{'index':n,'source':s['parse_clause'](a,n,28),'target':s['parse_clause'](b,n,28)}for n,(a,b)in enumerate(zip(sources,targets))]
 oldintake=W/'lanes/equality-seed/full-q-n-calculus/canonical-input-p-p0-source-intake.json';assert sha(oldintake)=='a0e3fad7dd2ec7f5bff5d6b370597bc290d7f5eb5609fcbf691d147ebe01107d'
 enclosing=W/'lanes/integration/q-canonical-output-p-intake/output-p-intake.json';assert sha(enclosing)=='2be21faced617af54569fff9584de5d31241d98400f58a3d39c558d334b7f2aa'
 A,C,First,Aligned=(s[k]for k in('A','C','First','Aligned'));inner,inner_aligned=s['inner'],s['inner_aligned']
 CDR,CDS,CW,CS,CP0=(s[k]for k in('CDR','CDS','CW','CS','CP0'));IDR,IDS,IW,IS,IP0=(s[k]for k in('IDR','IDS','IW','IS','IP0'))
 assert A==cf(2923)and C==cx(9292)and free(A)==free(C)==free(First)==free(Aligned)=={1,31}
 FULLDEFS={'IntermediateOutputP2923':A,'CanonicalOutputP9292':C,'CanonicalOutputPFirstAligned':First,'CanonicalOutputPBothAligned':Aligned,'CanonicalSecondBinderBefore':inner,'CanonicalSecondBinderAfter':inner_aligned,'IntermediateWell':IW,'RetainedCanonicalWell':CW,'IntermediateSubset':IS,'RetainedCanonicalSubset':CS,'IntermediateP0_2917':IP0,'RetainedCanonicalP0':CP0,'OriginalCanonicalP0_9286':cx(9286),'IntermediateRowDomain':IDR,'IntermediateSupportDomain':IDS,'RetainedCanonicalRowDomain':CDR,'RetainedCanonicalSupportDomain':CDS,'IntermediateGuardMatrix':I(IW,I(IS,IP0)),'RetainedCanonicalGuardMatrix':I(CW,I(CS,CP0))}
 intake=json.loads(enclosing.read_bytes());ei=reader(intake)
 assert all(ei(intake['definitions'][k])==v for k,v in FULLDEFS.items()if k in intake['definitions'])
 SOURCEPINS={'canonical_X0':s['g']['PINS']['canonical'][1],'intermediate_U':s['g']['PINS']['whole_u'][1],'field_intake':s['g']['PINS']['fields'][1],'output_intake':sha(enclosing)}
 FULLPOS={'canonical_C1':9457,'canonical_U':9325,'canonical_output_p':9292,'intermediate_output_p':2923,'target_outer_alignment':[[33,28],[34,29]],'canonical_well':5288,'intermediate_well':542,'canonical_subset':8325,'intermediate_subset':1928,'canonical_p0':9286,'intermediate_p0':2917,'intermediate_domain_probes':[29,30],'retained_domain_probes':[34,35]}
 CALLS={'p0':I(IP0,CP0),'well':I(CW,IW),'subset':I(CS,IS),'domain28':I(CDR,IDR),'domain29':I(CDS,IDS),'first_reverse':I(First,C),'second_reverse':I(Aligned,First)}
 def full_source_check(c):
  z=reader(c);assert c['format']=='complete-canonical-output-p-linked-v1'and c['export']=='intermediateOutputPToCanonical'
  assert c['source_pins']==SOURCEPINS and c['source_positions']==FULLPOS and c['parent_pins']==FULLPARENTS
  assert {k:z(j)for k,j in c['definitions'].items()}==FULLDEFS
  assert len(c['proof'])==55 and c['endpoint']==54 and z(c['output'])==I(A,C)
  for key,conclusion in CALLS.items():
   rows=[r for r in c['proof']if r['rule']=='CALL'and r['parent']==key]
   assert len(rows)==1 and rows[0]['args']==[]and z(rows[0]['formula'])==conclusion
 def p0_source_check(c):
  z=reader(c);assert c['format']=='complete-canonical-output-p-p0-linked-v1'and c['export']=='intermediateOutputP0ToCanonical'
  assert c['source_pins']=={'canonical':SOURCEPINS['canonical_X0'],'whole_u':SOURCEPINS['intermediate_U'],'fields':SOURCEPINS['field_intake'],'intake':sha(oldintake),'output_intake':sha(enclosing)}
  assert c['source_positions']=={'canonical_P0':9286,'intermediate_P0':2917,'whole_substitution':[33,28],'subsequent_substitution':[34,29],'subsequent_is_identity':True,'original_clause_positions':original_ids,'intermediate_clause_positions':target_ids}
  d=c['definitions'];assert set(d)=={'OriginalCanonicalP0','IntermediateP0','RetainedCanonicalP0','source_clauses','target_clauses'}
  assert z(d['OriginalCanonicalP0'])==cx(9286)and z(d['IntermediateP0'])==IP0 and z(d['RetainedCanonicalP0'])==CP0
  assert [z(j)for j in d['source_clauses']]==sources and[z(j)for j in d['target_clauses']]==targets
  assert z(c['output'])==I(IP0,CP0)and len(c['proof'])==161 and c['endpoint']==160
  assert c['parent_pins']=={**{f'gamma{n}':v for n,v in enumerate(GAMMAS)},'ops':OPS}
  for n in range(11):
   r=c['proof'][n];assert r['rule']=='CALL'and r['parent']==f'gamma{n}'and r['args']==[]and z(r['formula'])==I(sources[n],targets[n])
  left,right=sources[-1],targets[-1];assert len(c['conjunction_stages'])==10
  for stage,n in zip(c['conjunction_stages'],range(9,-1,-1)):
   left=s['BOTH'](sources[n],left);right=s['BOTH'](targets[n],right)
   assert stage=={'first_clause':n,'last_clause':10,'proof_row':25+15*(9-n)}and z(c['proof'][stage['proof_row']]['formula'])==I(left,right)
  assert left==IP0 and right==CP0
 # Import only the inspected native checker setup, with its source-bound GATE.
 checker=W/'lanes/logical-basis/bb195-metatheory/check-native-library-q218.py'
 assert sha(checker)=='b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750'
 nr=W/'lanes/equality-seed/full-q-n-calculus/review_native_implication_transport.py';assert sha(nr)=='e5c1ef4a68cd35245203af5062dd8320c0f258728b2aeda5e680889bd71e934e'
 setup=[]
 for st in ast.parse(checker.read_text()).body:
  if isinstance(st,ast.Assign)and isinstance(st.targets[0],ast.Tuple):break
  setup.append(st)
 env={'__file__':str(checker)};exec(compile(ast.Module(body=setup,type_ignores=[]),str(checker),'exec'),env);replay=env['ns']['replay']
 documents={};proved={};native={};refs={};inventory={};replays={};at={};inflight=set()
 def pathcheck(value):
  p=(W/value).resolve();assert p.is_relative_to(W.resolve());return p
 def read_pinned(path,pin):
  budget()
  if pin in documents:return documents[pin]
  raw=path.read_bytes();assert len(raw)<3*1048576 and hashlib.sha256(raw).hexdigest()==pin
  c=json.loads(raw);assert len(c['terms'])<50000
  documents[pin]=c;at[pin]=reader(c)
  inventory[pin]={'path':str(path.relative_to(W)).replace('\\','/'),'sha256':pin,'bytes':len(raw),'terms':len(c['terms']),'kind':'native'if'templates'in c else'linked'}
  return c
 def parents(c,pin):
  pins=c.get('parent_pins',{});files=c.get('parent_files')
  assert isinstance(files,dict)and isinstance(pins,dict)
  assert set(files)==set(pins)
  return {key:(pathcheck(files[key]),pins[key])for key in pins}
 def native_instance(pp,export,actual):
  assert isinstance(export,str)and export in native[pp]
  q=documents[pp];schema=native[pp][export];assert len(actual)==len(schema['parameters'])and not schema['guards']
  mapping=dict(zip(schema['parameters'],actual))
  @lru_cache(None)
  def inst(j):
   if j in mapping:return mapping[j]
   t=q['terms'][j]
   if t[0]=='NUM':return num(t[1])
   assert t[0]in('I','Q','R','E')and len(t)==3
   return mk(t[0],inst(t[1]),inst(t[2]))
  for a,b in schema.get('disequalities',[]):
   a,b=ts[inst(a)],ts[inst(b)];assert a[0]==b[0]=='NUM'and a[1]!=b[1]
  return inst(schema['output'])
 def linked_check(c,pin,parent_refs):
  # Only already validated parents may supply a theorem. No unchecked imports.
  assert c.get('parent_pins',{})==parent_refs
  get=reader(c);values=[];edges=[]
  for j,row in enumerate(c['proof']):
   kind=row['rule'];args=row['args'];assert isinstance(args,list)
   if kind=='CALL':
    key=row['parent'];assert key in parent_refs;pp=parent_refs[key];assert pp in proved
    actual=[get(a)for a in args];ex=row['export']
    if pp in native:result=native_instance(pp,ex,actual);edge=[(pp,ex,native[pp][ex]['endpoint'])]
    else:
     pc=documents[pp];assert not actual
     assert isinstance(ex,str)and pc.get('export')==ex
     result=proved[pp]['output'];edge=[(pp,None,pc['endpoint'])]
   elif kind=='MP':
    assert len(args)==2 and all(type(k)is int and 0<=k<j for k in args)
    major,minor=args;t=ts[values[major]];assert t[0]=='I'and t[1]==values[minor];result=t[2];edge=[(pin,None,k)for k in args]
   elif kind=='GEN':
    assert len(args)==2;label,prior=args;assert type(prior)is int and 0<=prior<j
    v=ts[get(label)];assert v[0]=='NUM';result=Q(v[1],values[prior]);edge=[(pin,None,prior)]
   else:raise AssertionError('unproved linked inference '+kind)
   assert get(row['formula'])==result,(pin,j,kind)
   values.append(result);edges.append(edge)
  end=c['endpoint'];assert type(end)is int and 0<=end<len(values)and values[end]==get(c['output'])
  return {'output':values[end],'values':values,'edges':edges}
 def validate(path,pin):
  budget()
  if pin in proved:return
  assert pin not in inflight;inflight.add(pin);c=read_pinned(path,pin)
  if 'templates'in c:
   assert c['source_pin']=='70cfd2c7fb18e49ac47d0e2ce9b578f4d3ef69943a8bad1efd72d167cea5ddfd'
   start=time.monotonic();done,_,_,counts=replay(c);replays[pin]={'seconds':time.monotonic()-start,'templates':len(done),'rows':sum(len(z['proof'])for z in done.values())}
   assert not counts.get('CODE_ALIAS_R00',0);native[pin]=done;proved[pin]={'native':True}
  else:
   assert c.get('format')in LINKED_FORMATS
   pp=parents(c,pin);refs[pin]={key:pair[1]for key,pair in pp.items()}
   for key,(p,ppin)in pp.items():validate(p,ppin)
   proved[pin]=linked_check(c,pin,refs[pin])
  inflight.remove(pin)
 fullroot=read_pinned(ROOT,ROOTPIN);root=read_pinned(pathcheck(fullroot['parent_files']['p0']),P0PIN)
 full_source_check(fullroot);p0_source_check(root)
 validate(ROOT,ROOTPIN)
 assert len(native)==61 and len(refs)==15
 for n,pin in enumerate(GAMMAS):assert proved[pin]['output']==I(sources[n],targets[n])
 assert proved[P0PIN]['output']==I(IP0,CP0)and proved[ROOTPIN]['output']==I(A,C)
 # Independently match the four concrete full-P native supplier definitions.
 expected_native={
 'well':{'RetainedCanonicalWell':CW,'IntermediateWell542':IW,'OriginalCanonicalWell5288':cx(5288),'CanonicalOutputP9292':C,'IntermediateOutputP2923':A},
 'subset':{'RetainedCanonicalSubset':CS,'IntermediateSubset1928':IS,'OriginalCanonicalSubset8325':cx(8325),'CanonicalOutputP9292':C,'IntermediateOutputP2923':A}}
 od={k:FULLDEFS[k]for k in('CanonicalOutputP9292','CanonicalOutputPFirstAligned','CanonicalOutputPBothAligned','CanonicalSecondBinderBefore','CanonicalSecondBinderAfter')}
 expected_native.update(first_reverse=od,second_reverse=od)
 for key,definitions in expected_native.items():
  pp=FULLPARENTS[key];doc=documents[pp];z=at[pp];assert {k:z(j)for k,j in doc['definitions'].items()}==definitions
  assert doc['parent_certificate_sha256']==OPS and doc['canonical_X0_pin']==SOURCEPINS['canonical_X0']
  row=next(r for r in fullroot['proof']if r['rule']=='CALL'and r['parent']==key)
  assert native_instance(pp,row['export'],[])==CALLS[key]
 for n in(28,29):
  pp=FULLPARENTS[f'domain{n}'];doc=documents[pp];z=at[pp]
  assert doc['source_intake_sha256']==sha(enclosing)and doc['source_positions']=={'row':n,'retained_probe':n+6,'middle_probe':2,'intermediate_probe':n+1}
  assert {k:z(j)for k,j in doc['definitions'].items()}=={'RetainedDomain':s['DOM'](n,n+6),'Probe2Domain':s['DOM'](n,2),'IntermediateDomain':s['DOM'](n,n+1)}
  assert proved[pp]['output']==CALLS[f'domain{n}']
 # Follow actual proof edges from the final row, including every native CALL.
 reached=set();todo=[(ROOTPIN,None,fullroot['endpoint'])];primitive=Counter()
 while todo:
  key=todo.pop()
  if key in reached:continue
  reached.add(key);pin,name,j=key
  if name is None:todo.extend(proved[pin]['edges'][j])
  else:
   r=native[pin][name]['proof'][j];kind=r['rule'];args=r['args']
   if kind=='CALL':ex=args[0];todo.append((pin,ex,native[pin][ex]['endpoint']))
   elif kind=='MP':todo.extend((pin,name,k)for k in args)
   elif kind=='GEN':todo.append((pin,name,args[1]))
   else:primitive[kind]+=1
 counts=Counter((p,n)for p,n,j in reached);linked_consumption=[];closed_native_consumption=[]
 assert {p for p,n,j in reached}==set(documents)
 for pin in refs:
  total=len(documents[pin]['proof']);used=counts[pin,None];assert total==used
  linked_consumption.append({'sha256':pin,'rows':total,'reachable_rows':used})
 assert counts[ROOTPIN,None]==55 and counts[P0PIN,None]==161
 for pin in refs:
  for row in documents[pin]['proof']:
   if row['rule']!='CALL':continue
   pp=refs[pin][row['parent']]
   if pp not in native or row['args']:continue
   name=row['export'];schema=native[pp][name];assert counts[pp,name]==len(schema['proof'])
   closed_native_consumption.append({'sha256':pp,'export':name,'rows':len(schema['proof']),'reachable_rows':counts[pp,name]})
 assert not(set(primitive)-{'R8','H1','H2','H3','H4','H5','H6','SYM','GATE_Q218'})
 negative=[]
 def reject(label,fn):
  budget()
  try:fn()
  except(AssertionError,KeyError,IndexError,ValueError,TypeError):negative.append(label)
  else:raise AssertionError('corruption accepted: '+label)
 def source_bad(edit,full=False):q=copy.deepcopy(fullroot if full else root);edit(q);(full_source_check if full else p0_source_check)(q)
 def linked_bad(edit,pin=P0PIN):q=copy.deepcopy(documents[pin]);edit(q);linked_check(q,pin,refs[pin])
 reject('omitted P0 source clause',lambda:source_bad(lambda q:q['definitions']['source_clauses'].pop()))
 reject('wrong P0 target order',lambda:source_bad(lambda q:q['definitions']['target_clauses'].reverse()))
 reject('unconditional P0 target',lambda:source_bad(lambda q:q.__setitem__('output',q['definitions']['RetainedCanonicalP0'])))
 reject('wrong original clause',lambda:source_bad(lambda q:q['source_positions']['original_clause_positions'].__setitem__(0,8386)))
 reject('wrong clause consumed',lambda:linked_bad(lambda q:q['proof'][1].__setitem__('parent','gamma0')))
 reject('unproved clause export',lambda:linked_bad(lambda q:q['proof'][0].__setitem__('export','notProved')))
 reject('unsupported IMPORT_COMPONENT',lambda:linked_bad(lambda q:q['proof'][0].update(rule='IMPORT_COMPONENT',component='gamma0')))
 reject('unsupported SUBST',lambda:linked_bad(lambda q:q['proof'][0].__setitem__('rule','SUBST')))
 reject('future MP reference',lambda:linked_bad(lambda q:next(r for r in q['proof']if r['rule']=='MP')['args'].__setitem__(0,len(q['proof']))))
 reject('future GEN reference',lambda:linked_bad(lambda q:next(r for r in q['proof']if r['rule']=='GEN')['args'].__setitem__(1,len(q['proof'])),GAMMAS[0]))
 reject('unproved P0 export in full proof',lambda:linked_bad(lambda q:q['proof'][0].__setitem__('export','unprovedP0'),ROOTPIN))
 reject('Well and Subset suppliers exchanged',lambda:linked_bad(lambda q:next(r for r in q['proof']if r['rule']=='CALL'and r['parent']=='well').__setitem__('parent','subset'),ROOTPIN))
 reject('unproved outer reverse export',lambda:linked_bad(lambda q:next(r for r in q['proof']if r['rule']=='CALL'and r['parent']=='first_reverse').__setitem__('export','unprovedOuter'),ROOTPIN))
 reject('wrong retained domain stage',lambda:source_bad(lambda q:q['definitions'].__setitem__('RetainedCanonicalRowDomain',q['definitions']['IntermediateRowDomain']),True))
 reject('omitted Well guard',lambda:source_bad(lambda q:q['definitions'].__setitem__('IntermediateGuardMatrix',q['definitions']['IntermediateP0_2917']),True))
 reject('unfinished outer binder stage',lambda:source_bad(lambda q:q['definitions'].__setitem__('CanonicalOutputP9292',q['definitions']['CanonicalOutputPBothAligned']),True))
 # Serialize the changed full formula as a valid DAG; do not use dangling IDs.
 def append_formula(q,j):
  memo={};pool=q['terms']
  def put(k):
   if k in memo:return memo[k]
   t=ts[k];a=list(t)if t[0]=='NUM'else[t[0],put(t[1]),put(t[2])];memo[k]=len(pool);pool.append(a);return memo[k]
  return put(j)
 def wrong_ambient(q):q['definitions']['CanonicalOutputP9292']=append_formula(q,sub(C,31,30))
 reject('ambient free relation31 changed',lambda:source_bad(wrong_ambient,True))
 for key in('well','subset'):
  bad=copy.deepcopy(documents[FULLPARENTS[key]]);assert bad['templates'][-1]['disequalities'];bad['templates'][-1]['disequalities'].pop(0)
  reject('actual reached '+key+' native guard removed',lambda bad=bad:replay(bad))
 budget()
 for pin,item in inventory.items():assert sha(W/item['path'])==pin
 authorpins={FULLPARENTS['well'],FULLPARENTS['subset']}
 report.update(status='INDEPENDENT_COMPLETE_OUTPUT_P_SOURCE_NATIVE_LINKED_CONSUMPTION_PASS',certificate_sha256=ROOTPIN,P0_certificate_sha256=P0PIN,source_prefix_sha256=sha(src),source_intake_sha256=sha(enclosing),native_checker_sha256=sha(checker),native_row_semantics_sha256=sha(nr),exact_export=fullroot['export'],source_direction='Intermediate output-P2923 -> canonical output-P9292',free_labels=[1,31],full_definition_count=len(FULLDEFS),full_native_supplier_definitions_checked=True,source_U_P_ancestry=s['paths'],P0_support_substitution_34_to_29_is_literal_identity=True,clause_count=11,right_associated_conjunction_maps=10,root_rows=55,reachable_root_rows=55,P0_rows=161,reachable_P0_rows=161,unique_native_libraries=len(native),linked_proofs=len(refs),native_replays=replays,linked_consumption=linked_consumption,closed_native_consumption=closed_native_consumption,reachable_rows_total=len(reached),reachable_primitive_rules=dict(primitive),negative_controls=negative,inventory=list(inventory.values()),source_grammar=clause_grammar,reviewer_authored_dependencies=[inventory[p]for p in authorpins],independence_limitation='Reviewer authored the two enclosing output-P Well and Subset guard leaves and reused source intake. All clause proofs and outer/domain suppliers were produced by other agents. This uses independent source reconstruction and recursive rule/consumption checking; separate root replay is required for full independence.',largest_artifact_bytes=max(x['bytes']for x in inventory.values()),largest_artifact_terms=max(x['terms']for x in inventory.values()),elapsed_seconds=time.monotonic()-START,scope='Complete exact output-P implication only. No complete U/X0, intended-theory calibration, literal-machine or kernel theorem. No producer checker imports, legacy import rule, proof-tree expansion or numeral expansion.')
try:run()
except Exception as e:report.update(status='BOUNDED_REVIEW_FAILED_NOT_ACCEPTED',error=repr(e),traceback=traceback.format_exc(limit=7),elapsed_seconds=time.monotonic()-START)
raw=(json.dumps(report,indent=2)+'\n').encode();assert len(raw)<3*1048576
with OUT.open('xb')as f:f.write(raw)
print(json.dumps({k:v for k,v in report.items()if k not in('inventory','source_grammar','native_replays','linked_consumption','closed_native_consumption','reviewer_authored_dependencies','source_U_P_ancestry')},indent=2))
