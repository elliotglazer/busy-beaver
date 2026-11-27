"""Independent source and recursive proof audit of the output-side whole-U stage."""
from pathlib import Path
from functools import lru_cache
from collections import Counter
from datetime import datetime,timezone
import ast,copy,hashlib,json,time,traceback
START=time.monotonic();HERE=Path(__file__).resolve().parent;W=HERE.parents[2]
OUT=HERE/'review.json';assert not OUT.exists()
ROOT=W/'lanes/integration/q-output-p-complete/native-canonical-output-p-complete-linked-certificate.json'
STAGE=W/'lanes/integration/q-whole-u-output-stage/native-whole-u-output-stage-linked-certificate.json'
STAGEPIN='be0b1d72a59a54367e0b5508b49749934303b88e927af612728a3b0082c60618'
MULTIPIN='d351c71ffa9284031520e3801c45c9e21d50dab69a8b1865bc78304cb41a3148'
ROOTPIN='37c36dabfbbfeec351dd5f11a6cf00290e44c1c79ef5ccccf68fa6e23d196097'
P0PIN='956c1621d580db7df0d903c4c3bd902b1e461d9283aec8c039ac10747d54ede0'
DOMAIN='c4fbb57fa9b71ffa67c8c3b942244719b98b399e94402b8232c924db84950089';OPS='65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c'
GAMMAS=['da472412620c6cd98e08e96f1f9965a6acc54069a521570ea6d633006813ef8e','4c9238d372d671aa42f5f218f47d65e11d22e268833c1ac74da67f4bbc48ae6e','df9f012fe4b7a6da3175c7037778d8a29637b212abd6c625b5fe5e5512f2a82b','e2cda322a846f5d60e920e3f6bae672c5a8592a78b38273d854cd05505aa8e6f','9369a1ce0906321db6c611ad7963fc6f3d005fdcb21f5ef8b638a2296d98b909','fb6c3e29747ca6fdb538132ea9754570a487e8a55c5fbc43bd3afbe38c0eb3eb','2ad20e974fb4e7835245bce3ace0283b260185d2f83e90f282eeaa98c5b4d410','6d286a5bf9c7387962b83d35a058baa3f4c8f529d18ee65080a41a6313d571ea','1ecd7228e72653c3b3c62a35f22f764f4ce7f778e88b88f87b1b828c33c3d6fc','92b7b1cbd42e523bb5da574f183facd74cb43e37a858c684ef1fd7076f4e1a27','ab50ebc1070193f964ab78868d22dc34b2e8b1560e445333ff4f0726dc77a644']
FULLPARENTS={'p0':P0PIN,'well':'ba7edf00b2e2376083f687d91f64b5340bb1daaa3978cfec3b6d5e72cd0f27c6','subset':'463b9d5704695795655e5b6c81d9b9720a1292a9e40b884592d57eff622e85fc','domain28':'96ea0fcb28183fffa52058d9681fbb008843416849cd144333f272f21d46e150','domain29':'53a364283ea205e6b5c1b0b9b2e08d3484406f2af750fe74028133ab0946dd1d','first_reverse':'aa31b9611f76fdba7f012a2f5763467a37def24d69805fa43136795319b022a7','second_reverse':'e548ec99809607e8e8d322bf950ed50369fc372fd04a60ffec8731f79fe244cd','ops':OPS}
LINKED_FORMATS={'exact-whole-u-output-stage-linked-v1','complete-canonical-output-p-linked-v1','complete-canonical-output-p-p0-linked-v1','enclosing-output-p-domain-linked-v1'}|{f'complete-canonical-output-p-gamma{n}-linked-v1'for n in range(11)}
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
report={'utc':datetime.now(timezone.utc).isoformat(),'reviewer_sha256':sha(Path(__file__))}
def budget():assert time.monotonic()-START<24.5,'bounded independent review deadline'
def run():
 global ts,mk,num,I,Q,F,at,documents,proved,native,refs,inventory,replays
 src=W/'lanes/integration/q-canonical-output-p-intake/intake.py';assert sha(src)=='309b3cc393188cd2d3c43863f15312f134a8996010a79871dff97ec7412dff2f'
 usource=W/'lanes/integration/q-whole-u-stages-source-review/review-v2.py';assert sha(usource)=='a185f12be64694499bb3a412bab6bee3f31f92cd1d9ef790b6c5fe0647d84a39'
 # Execute only the independently authored source reconstruction, before the
 # manifest/control/output code. No producer source or proof checker is imported.
 f=next(x for x in ast.parse(usource.read_text()).body if isinstance(x,ast.FunctionDef)and x.name=='run');body=[]
 for st in f.body:
  if isinstance(st,ast.Assign)and any(isinstance(t,ast.Name)and t.id=='defs'for t in st.targets):break
  body.append(st)
 f.name='independent_u_source';f.body=body+[ast.Return(value=ast.Call(func=ast.Name(id='locals',ctx=ast.Load()),args=[],keywords=[]))]
 us={'W':W,'sha':sha,'budget':budget,'ast':ast,'json':json,'hashlib':hashlib,'lru_cache':lru_cache};exec(compile(ast.fix_missing_locations(ast.Module(body=[f],type_ignores=[])),str(usource),'exec'),us)
 u=us['independent_u_source']();s=u['s'];ts=s['ts'];mk=s['mk'];num=s['num'];I=s['I'];Q=s['Q'];F=s['F'];free=s['free'];sub=s['sub'];pair=s['pair'];both=s['both'];cx=s['cx'];cf=s['cf'];reader=s['reader']
 UA,UC,HU,IU,CU=(u[k]for k in('A','C','HU','IU','CU'))
 STAGEPARENTS={'output_p':ROOTPIN,'output_well':'eb2603618c3806800f14441f0e35c79081c39ae4d1be3daec0e8409704bc29cb','union':'4f2242beb17eeee313600b7d87a9b8e4ea057bad766a9efe2db96d7ba418c1d7','domains':MULTIPIN,'ops':OPS}
 STAGEEXPORTS={'output_p':['intermediateOutputPToCanonical'],'output_well':['intermediateUOutputWellToCanonicalC1OutputWell'],'union':['intermediateUUnionToCanonicalC1Union'],'domains':['output_row31','output_support32'],'ops':['composition','distribution','k','nativeS']}
 STAGEDEFS={'HybridCanonicalInputsIntermediateOutputs':HU,'CanonicalU9325':CU,'OriginalIntermediateU':IU,'OldOutputPayload':u['payloadA'],'CanonicalOutputPayload':u['payloadC'],'OldExistentialOutput':u['output'](UA),'CanonicalExistentialOutput':u['output'](UC),'CanonicalInputRowDomain':UC[0],'CanonicalInputSupportDomain':UC[1],'CanonicalInputWell':UC[2],'CanonicalInputP':UC[3],'IntermediateOutputRowDomain':UA[4],'CanonicalOutputRowDomain':UC[4],'IntermediateOutputSupportDomain':UA[5],'CanonicalOutputSupportDomain':UC[5],'IntermediateOutputWell':UA[6],'CanonicalOutputWell':UC[6],'IntermediateOutputP':UA[7],'CanonicalOutputP':UC[7],'IntermediateUnion':UA[8],'CanonicalUnion':UC[8]}
 def stage_source_check(c):
  get=reader(c);assert c['format']=='exact-whole-u-output-stage-linked-v1'and c['export']=='canonicalInputsIntermediateOutputsUToCanonicalU'
  assert c['parent_pins']==STAGEPARENTS and c['parent_exports']==STAGEEXPORTS
  assert c['source_pins']=={'canonical_X0':'07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f','intermediate_U':'ed38b035e0b1079a1daa78d89f586a7e42985d2323c6840a77fe03febb10a4c7','field_packet':MULTIPIN,'whole_U_source_intake':'073b833410a8c00011cf241d7728bb6e12717a158f726bd86a2df10032349c5a'}
  assert c['source_positions']=={'canonical_C1':9457,'canonical_U':9325,'canonical_input_fields':[723,728,3209,8084],'intermediate_output_fields_in_domain_packet':[1845,1848,1863,2923,2951],'canonical_output_fields':[1006,1011,4246,9292,9301],'shared_output_binders':[31,32],'unchanged_input_binders':[29,30]}
  assert {k:get(j)for k,j in c['definitions'].items()}==STAGEDEFS and get(c['output'])==I(HU,CU)
  assert free(HU)==free(CU)=={1,27}and len(c['proof'])==101 and c['endpoint']==100
  used={k:set()for k in STAGEEXPORTS}
  for row in c['proof']:
   if row['rule']=='CALL':
    assert row['parent']in STAGEEXPORTS and row['export']in STAGEEXPORTS[row['parent']];used[row['parent']].add(row['export'])
  assert used=={k:set(v)for k,v in STAGEEXPORTS.items()}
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
  inventory[pin]={'path':str(path.relative_to(W)).replace('\\','/'),'sha256':pin,'bytes':len(raw),'terms':len(c['terms']),'kind':'native'if'templates'in c else'multi'if'proofs'in c else'linked'}
  return c
 def parents(c,pin):
  pins=c.get('parent_pins',{});files=c.get('parent_files')
  if files is None:
   assert pin==MULTIPIN and pins=={'domain':DOMAIN,'ops':OPS};files={'domain':'lanes/q-machine/viable-alternative/native-domain-probe-schema-certificate.json','ops':'lanes/k-schema/viable-alternative/native-neighborhood-probe-change-certificate.json'}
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
 def linked_check(c,pin,parent_refs,proof_name=None):
  # Only already validated parents may supply a theorem. No unchecked imports.
  assert c.get('parent_pins',{})==parent_refs
  get=reader(c);values=[];edges=[]
  for j,row in enumerate(c['proof']):
   kind=row['rule'];args=row['args'];assert isinstance(args,list)
   if kind=='CALL':
    key=row['parent'];assert key in parent_refs;pp=parent_refs[key];assert pp in proved
    actual=[get(a)for a in args];ex=row['export']
    if pp in native:result=native_instance(pp,ex,actual);edge=[(pp,ex,native[pp][ex]['endpoint'])]
    elif pp==MULTIPIN:
     assert not actual and isinstance(ex,str)and ex in proved[pp]['exports']
     if pin==STAGEPIN:assert ex in('output_row31','output_support32')
     selected=proved[pp]['exports'][ex];result=selected['output'];edge=[(pp,ex,4)]
    else:
     pc=documents[pp];assert not actual
     assert isinstance(ex,str)and pc.get('export')==ex
     result=proved[pp]['output'];edge=[(pp,None,pc['endpoint'])]
   elif kind=='MP':
    assert len(args)==2 and all(type(k)is int and 0<=k<j for k in args)
    major,minor=args;t=ts[values[major]];assert t[0]=='I'and t[1]==values[minor];result=t[2];edge=[(pin,proof_name,k)for k in args]
   elif kind=='GEN':
    assert len(args)==2;label,prior=args;assert type(prior)is int and 0<=prior<j
    v=ts[get(label)];assert v[0]=='NUM';result=Q(v[1],values[prior]);edge=[(pin,proof_name,prior)]
   else:raise AssertionError('unproved linked inference '+kind)
   assert get(row['formula'])==result,(pin,j,kind)
   values.append(result);edges.append(edge)
  end=c['endpoint'];assert type(end)is int and 0<=end<len(values)and values[end]==get(c['output'])
  return {'output':values[end],'values':values,'edges':edges}
 def multi_check(c):
  assert c['format']=='exact-canonical-u-four-domain-arrows-v1'and c['parent_pins']=={'domain':DOMAIN,'ops':OPS}
  assert c['source_U_pin']=='ed38b035e0b1079a1daa78d89f586a7e42985d2323c6840a77fe03febb10a4c7'and c['canonical_X0_pin']=='07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f'
  get=reader(c);defs=c['definitions'];assert set(defs)=={'AlignedIntermediateU','CanonicalC1U9325','old_fields','canonical_fields'}
  assert get(defs['AlignedIntermediateU'])==IU and get(defs['CanonicalC1U9325'])==CU and [get(j)for j in defs['old_fields']]==UA and[get(j)for j in defs['canonical_fields']]==UC
  expected=[('input_row29',29,30,25,0),('input_support30',30,31,26,1),('output_row31',31,27,32,4),('output_support32',32,28,33,5)]
  assert len(c['proofs'])==4;exports={}
  for pr,(name,row,probe_from,probe_to,index)in zip(c['proofs'],expected):
   assert pr['name']==name and pr['row']==row and pr['probe_from']==probe_from and pr['probe_to']==probe_to and len(pr['proof'])==5 and pr['endpoint']==4
   want=I(UC[index],UA[index])if index<4 else I(UA[index],UC[index]);assert get(pr['output'])==want
   q={'terms':c['terms'],'parent_pins':c['parent_pins'],'proof':pr['proof'],'output':pr['output'],'endpoint':pr['endpoint']}
   exports[name]=linked_check(q,MULTIPIN,c['parent_pins'],name);assert exports[name]['output']==want
  return {'exports':exports}
 def validate(path,pin):
  budget()
  if pin in proved:return
  assert pin not in inflight;inflight.add(pin);c=read_pinned(path,pin)
  if 'templates'in c:
   assert c['source_pin']=='70cfd2c7fb18e49ac47d0e2ce9b578f4d3ef69943a8bad1efd72d167cea5ddfd'
   start=time.monotonic();done,_,_,counts=replay(c);replays[pin]={'seconds':time.monotonic()-start,'templates':len(done),'rows':sum(len(z['proof'])for z in done.values())}
   assert not counts.get('CODE_ALIAS_R00',0);native[pin]=done;proved[pin]={'native':True}
  elif 'proofs'in c:
   assert pin==MULTIPIN;pp=parents(c,pin);refs[pin]={key:v[1]for key,v in pp.items()}
   for key,(p,ppin)in pp.items():validate(p,ppin)
   proved[pin]=multi_check(c)
  else:
   assert c.get('format')in LINKED_FORMATS
   pp=parents(c,pin);refs[pin]={key:pair[1]for key,pair in pp.items()}
   for key,(p,ppin)in pp.items():validate(p,ppin)
   proved[pin]=linked_check(c,pin,refs[pin])
  inflight.remove(pin)
 fullroot=read_pinned(ROOT,ROOTPIN);root=read_pinned(pathcheck(fullroot['parent_files']['p0']),P0PIN)
 full_source_check(fullroot);p0_source_check(root)
 stage=read_pinned(STAGE,STAGEPIN);stage_source_check(stage)
 validate(STAGE,STAGEPIN)
 assert len(native)==63 and MULTIPIN in proved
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
 reached=set();todo=[(STAGEPIN,None,stage['endpoint'])];primitive=Counter()
 while todo:
  key=todo.pop()
  if key in reached:continue
  reached.add(key);pin,name,j=key
  if pin==MULTIPIN:todo.extend(proved[pin]['exports'][name]['edges'][j])
  elif name is None:todo.extend(proved[pin]['edges'][j])
  else:
   r=native[pin][name]['proof'][j];kind=r['rule'];args=r['args']
   if kind=='CALL':ex=args[0];todo.append((pin,ex,native[pin][ex]['endpoint']))
   elif kind=='MP':todo.extend((pin,name,k)for k in args)
   elif kind=='GEN':todo.append((pin,name,args[1]))
   else:primitive[kind]+=1
 counts=Counter((p,n)for p,n,j in reached);linked_consumption=[];closed_native_consumption=[]
 assert {p for p,n,j in reached}==set(documents)
 for pin in refs:
  if pin==MULTIPIN:continue
  total=len(documents[pin]['proof']);used=counts[pin,None];assert total==used
  linked_consumption.append({'sha256':pin,'rows':total,'reachable_rows':used})
 assert counts[ROOTPIN,None]==55 and counts[P0PIN,None]==161 and counts[STAGEPIN,None]==101
 assert counts[MULTIPIN,'output_row31']==counts[MULTIPIN,'output_support32']==5 and counts[MULTIPIN,'input_row29']==counts[MULTIPIN,'input_support30']==0
 for pin in refs:
  if pin==MULTIPIN:continue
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
 def stage_bad(edit):q=copy.deepcopy(stage);edit(q);stage_source_check(q)
 def replace_stage(name,value):
  def edit(q):q['definitions'][name]=append_formula(q,value)
  return edit
 reject('stage claims original intermediate U',lambda:stage_bad(replace_stage('HybridCanonicalInputsIntermediateOutputs',IU)))
 reject('stage changes canonical input P',lambda:stage_bad(replace_stage('CanonicalInputP',UA[3])))
 reject('stage omits Union',lambda:stage_bad(replace_stage('CanonicalOutputPayload',s['BOTH'](UC[6],UC[7]))))
 reject('stage changes shared output witness',lambda:stage_bad(replace_stage('CanonicalOutputP',sub(UC[7],31,32))))
 reject('stage unproved output-P parent',lambda:linked_bad(lambda q:q['parent_pins'].__setitem__('output_p',P0PIN),STAGEPIN))
 reject('stage wrong named domain export',lambda:linked_bad(lambda q:next(r for r in q['proof']if r['rule']=='CALL'and r['parent']=='domains').__setitem__('export','input_row29'),STAGEPIN))
 reject('stage unsupported metadata import',lambda:linked_bad(lambda q:q['proof'][0].__setitem__('rule','IMPORT_COMPONENT'),STAGEPIN))
 reject('stage future GEN',lambda:linked_bad(lambda q:next(r for r in q['proof']if r['rule']=='GEN')['args'].__setitem__(1,len(q['proof'])),STAGEPIN))
 def multi_bad(edit):q=copy.deepcopy(documents[MULTIPIN]);edit(q);multi_check(q)
 reject('named domain proof future MP',lambda:multi_bad(lambda q:q['proofs'][2]['proof'][2]['args'].__setitem__(0,5)))
 reject('named domain proof invalid literal guard',lambda:multi_bad(lambda q:q['proofs'][2]['proof'][1]['args'].__setitem__(1,q['proofs'][2]['proof'][1]['args'][0])))
 for key in('output_well','union'):
  bad=copy.deepcopy(documents[STAGEPARENTS[key]]);chosen=next(z for z in bad['templates']if z['name']==STAGEEXPORTS[key][0]);assert chosen['disequalities'];chosen['disequalities'].pop(0)
  reject('stage '+key+' actual native guard removed',lambda bad=bad:replay(bad))
 budget()
 for pin,item in inventory.items():assert sha(W/item['path'])==pin
 authorpins={FULLPARENTS['well'],FULLPARENTS['subset']}
 report.update(status='INDEPENDENT_WHOLE_U_OUTPUT_STAGE_SOURCE_NATIVE_LINKED_CONSUMPTION_PASS',stage_certificate_sha256=STAGEPIN,output_P_certificate_sha256=ROOTPIN,P0_certificate_sha256=P0PIN,independent_U_source_reviewer_sha256=sha(usource),independent_U_source_manifest_sha256='e25b94110cbf741de75b44572be947b130b3df11e18e1b31d8e48e0cab708538',source_prefix_sha256=sha(src),native_checker_sha256=sha(checker),native_row_semantics_sha256=sha(nr),exact_export=stage['export'],source_direction='Hybrid canonical-input/intermediate-output U -> canonical U9325',free_labels=[1,27],stage_definition_count=len(STAGEDEFS),unchanged_canonical_input_fields=4,shared_universals=[29,30],shared_existentials=[31,32],stage_rows=101,reachable_stage_rows=101,output_P_rows=55,reachable_output_P_rows=55,P0_rows=161,reachable_P0_rows=161,clause_count=11,right_associated_conjunction_maps=10,unique_native_libraries=len(native),linked_proofs=len(refs)-1,named_multi_proof_packets=1,named_domain_proofs_replayed=4,named_domain_proofs_consumed=['output_row31','output_support32'],multi_rows_consumed=10,source_grammar=u['req'],native_replays=replays,linked_consumption=linked_consumption,closed_native_consumption=closed_native_consumption,reachable_rows_total=len(reached),reachable_certificates=len({p for p,n,j in reached}),reachable_primitive_rules=dict(primitive),negative_controls=negative,inventory=list(inventory.values()),reviewer_authored_dependencies=[inventory[p]for p in authorpins],independence_limitation='Reviewer authored two enclosing output-P Well/Subset leaves in the recursive output-P closure. All stage and other proof suppliers were authored by others. Root separate replay remains required.',prior_source_attempt='Preserved failed source reviewer912fa9d8/receipt2b7eb4b3: incorrect independent union-role assumption, corrected from raw App rows31,27,29 in source review-v2. No source or proof changed.',largest_artifact_bytes=max(x['bytes']for x in inventory.values()),largest_artifact_terms=max(x['terms']for x in inventory.values()),elapsed_seconds=time.monotonic()-START,scope='Only hybrid canonical-input/intermediate-output U implies canonicalU9325. No input-P closure replayed and no original-intermediate-U/full U composition, C1/X0, theory, machine or kernel claim.')

try:run()
except Exception as e:report.update(status='BOUNDED_REVIEW_FAILED_NOT_ACCEPTED',error=repr(e),traceback=traceback.format_exc(limit=7),elapsed_seconds=time.monotonic()-START)
raw=(json.dumps(report,indent=2)+'\n').encode();assert len(raw)<3*1048576
with OUT.open('xb')as f:f.write(raw)
print(json.dumps({k:v for k,v in report.items()if k not in('inventory','source_grammar','native_replays','linked_consumption','closed_native_consumption','reviewer_authored_dependencies','source_U_P_ancestry')},indent=2))
