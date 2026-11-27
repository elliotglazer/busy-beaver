"""Independent native proof audit for the exact old-output Gamma2 output-row existential."""
from pathlib import Path
from functools import lru_cache
from collections import Counter
from datetime import datetime,timezone
import ast,copy,hashlib,json,time,traceback
INDEX=2
START=time.monotonic();HERE=Path(__file__).resolve().parent;W=HERE.parents[2];OUT=HERE/'gamma2-stage3-review-v2.json';assert not OUT.exists()
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
report={'utc':datetime.now(timezone.utc).isoformat(),'reviewer_sha256':sha(Path(__file__)),'gamma':INDEX}
OPS='65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c'
PINS=[None,None,('lanes/integration/q-old-output-gamma2/native-old-output-gamma2-output-row-certificate.json','10905aed14da5050af4018bea8738f6f48979a57391201db0fd2a3ecc31a29b5')]
def budget():assert time.monotonic()-START<24.5
def run():
 # Reconstruct exact expected endpoints afresh using the read independent source
 # checker, stopping before its artifact writes. No producer modules are read.
 src=HERE/'source_contracts.py';assert sha(src)=='c0d0d5f954d6e2bb3e3f730f088c93ecddfe30a45dce5762ca3fced81fedda8c'
 fn=next(z for z in ast.parse(src.read_text()).body if isinstance(z,ast.FunctionDef)and z.name=='run');body=[]
 for st in fn.body:
  if isinstance(st,ast.Assign)and any(isinstance(t,ast.Name)and t.id=='terms'for t in st.targets):break
  body.append(st)
 fn.name='source_only';fn.body=body+[ast.Return(value=ast.Call(func=ast.Name(id='locals',ctx=ast.Load()),args=[],keywords=[]))]
 env={'W':W,'HERE':HERE,'sha':sha,'ast':ast,'json':json,'copy':copy};exec(compile(ast.fix_missing_locations(ast.Module(body=[fn],type_ignores=[])),str(src),'exec'),env)
 sc=env['source_only']();g=sc['g'];ts=g['t'];mk=g['mk'];I=g['I'];NEG=g['NEG'];free=g['fv'];labels=g['labels'];N=g['N'];pair=g['im'];expected=sc['expected']
 ED=g['ED'];EX=g['EX'];AND=g['AND'];AD=g['AD'];D=g['D'];APP=g['APP'];WELL=g['WELL'];IFF=g['IFF'];sub=g['sub'];alld=g['alld'];exd=g['exd'];both=g['both']
 RAW=g['ca'][2];ULTIMATE=g['cb'][2];assert RAW==g['ar'](6716)and ULTIMATE==g['cr'](396)
 _,d20,j=alld(RAW,20);_,d12,j=alld(j,12);w1,j=pair(j)
 _,d22,j=alld(j,22);_,d31,j=alld(j,31);w2,packet=pair(j)
 assert [d20,d12,d22,d31]==[D(20),D(12),D(22),D(31)]and w1==WELL(20,12)and w2==WELL(22,31)
 _,d27,SRC=exd(packet,27);_,d28,payload=exd(SRC,28);ow,fil=both(payload)
 assert d27==D(27)and d28==D(28)and ow==WELL(27,28)
 union=I(NEG(APP(20,6,7)),APP(22,6,7))
 FILTER=AD(6,AD(7,IFF(APP(27,6,7),AND(APP(17,6,7),union))))
 assert fil==FILTER and SRC==ED(28,AND(WELL(27,28),FILTER))
 _,B28=g['ex'](SRC);assert 23 not in labels(B28);B23=sub(B28,28,23);TGT=EX(23,B23);REQ=I(SRC,TGT)
 assert TGT==ED(23,AND(WELL(27,23),FILTER))and sub(B23,23,28)==B28 and sub(FILTER,28,23)==FILTER
 assert free(SRC)==free(TGT)==free(FILTER)=={1,17,20,22,27}
 assert g['ar'](6700)==SRC and g['ar'](6691)==FILTER and g['ar'](6706)==packet
 assert g['ar'](6540)==w1 and g['ar'](6672)==w2 and g['ar'](6548)==d28 and g['ar'](6563)==ow
 _,_,j=alld(ULTIMATE,12);_,_,j=alld(j,21);tw1,j=pair(j)
 _,_,j=alld(j,3);_,_,j=alld(j,14);tw2,j=pair(j)
 assert tw1==WELL(12,21)and tw2==WELL(3,14)
 _,_,j=exd(j,22);_,_,j=exd(j,23);tw,tf=both(j)
 target_tail=I(NEG(APP(12,6,7)),APP(3,6,7))
 target_filter=AD(6,AD(7,IFF(APP(22,6,7),AND(APP(17,6,7),target_tail))))
 assert tw==WELL(22,23)and tf==target_filter
 _,ROWBODY=g['ex'](ED(27,TGT));assert 22 in free(ROWBODY)
 EARLY=EX(22,sub(ROWBODY,27,22));assert free(ED(27,TGT))=={1,17,20,22}and free(EARLY)=={1,17,20}

 docs={};inputs={}
 def load(name,path,pin):
  raw=(W/path).read_bytes();assert len(raw)<3*1048576 and hashlib.sha256(raw).hexdigest()==pin;c=json.loads(raw);assert len(c.get('terms',[]))<50000
  inputs[name]={'path':path,'sha256':pin,'bytes':len(raw),'terms':len(c.get('terms',[]))};docs[name]=c;return c
 c=load('candidate',*PINS[INDEX]);opspath='lanes/k-schema/viable-alternative/native-neighborhood-probe-change-certificate.json';ops=load('ops',opspath,OPS)
 cp=load('contracts','lanes/integration/q-old-output-gamma01-independent-review/source-contracts.json','ef8724c6fc44f3f65226d91bc30fd1826aafddf725767b444b89a9e6c2067784')
 def at(doc):
  @lru_cache(None)
  def get(j):
   assert type(j)is int and 0<=j<len(doc['terms']);r=doc['terms'][j]
   if r[0]=='NUM':assert len(r)==2 and type(r[1])is int and r[1]>=0;return N(r[1])
   assert r[0]in('I','Q','R','E')and len(r)==3 and all(type(k)is int and 0<=k<j for k in r[1:]);return mk(r[0],get(r[1]),get(r[2]))
  return get
 assert {k:at(cp)(v)for k,v in cp['roots'].items()}==expected
 plan=load('source_plan','lanes/integration/q-old-output-gamma2/source-formulas.json','dffc6902e5ccc778bbc5aa40575011fd28e6f4c2663120a75f9fe6931e49206f');pr=at(plan)
 for name,want in [('RawGamma2Source6716',RAW),('RawGamma2Target396',ULTIMATE),('CompleteGamma2Required',I(RAW,ULTIMATE)),('OriginalFullUnionFilter',FILTER),('OriginalFirstParameterWell',w1),('OriginalSecondParameterWell',w2),('SmallestSupportSource',SRC),('SmallestSupportTarget',TGT),('SmallestSupportRequired',REQ)]:assert pr(plan['roots'][name])==want
 def RP(a,b,body):return AD(a,AD(b,I(WELL(a,b),body)))
 O1=ED(27,TGT);S2=RP(22,31,O1);qa,SB=g['q'](S2)
 assert qa==22 and 3 not in labels(SB)
 TB=sub(SB,22,3);T2=g['Q'](3,TB);SREQ=I(S2,T2)
 F3=sub(FILTER,22,3);O3=ED(27,ED(23,AND(WELL(27,23),F3)))
 assert T2==RP(3,31,O3) and sub(TB,3,22)==SB and 22 not in labels(T2)
 assert free(S2)==free(T2)=={1,17,20}
 assert RAW==RP(20,12,RP(22,31,ED(27,SRC)))
 for name,want in [('LocalStage2Required',SREQ),('LocalStage2SourceBody',SB),('WholeIntermediate0',RAW),('WholeIntermediate1',RP(20,12,S2)),('WholeIntermediate2',RP(20,12,T2))]:assert pr(plan['roots'][name])==want,name
 S3=O3;xa,SB3=g['ex'](S3);assert xa==27 and 22 not in labels(SB3)
 TB3=sub(SB3,27,22);T3=EX(22,TB3);SREQ=I(S3,T3);F22=sub(F3,27,22)
 target_inner=ED(23,AND(WELL(22,23),F22))
 assert T3==ED(22,target_inner) and sub(TB3,22,27)==SB3 and 27 not in labels(T3)
 assert free(S3)==free(T3)=={1,3,17,20}
 assert free(F3)=={1,3,17,20,27} and free(F22)=={1,3,17,20,22}
 for name,want in [('LocalStage3Required',SREQ),('LocalStage3SourceBody',NEG(SB3)),('WholeIntermediate3',RP(20,12,RP(3,31,T3)))]:assert pr(plan['roots'][name])==want,name
 exdefs={'OriginalGamma2_6716':RAW,'UltimateGamma2_396':ULTIMATE,
 'SourceOutputExists27':S3,'TargetOutputExists22':T3,
 'SourceNegatedTypedBody':NEG(SB3),'TargetNegatedTypedBody':NEG(TB3),
 'SourceFullUnionFilter':F3,'TargetFullUnionFilter':F22,'OriginalFullUnionFilter':FILTER,
 'RetainedFirstParameterWell20_12':w1,'RetainedSecondParameterWell3_31':WELL(3,31),
 'SourceOutputWell27_23':WELL(27,23),'TargetOutputWell22_23':WELL(22,23),
 'SourceDomain27':D(27),'TargetDomain22':D(22),'RetainedDomain23':D(23),
 'UnsafeSourceWithParameter22':O1}
 FORMATS=[None,None,'native-old-output-gamma2-output-row27-to22-after-parameter3-v1'];EXPORT='oldOutputGamma2OutputRow27To22AfterParameter3'
 sourcepins=[None,None,{'C1_witness':'4ff4d4064fb41f21e6b4ca360881751c964aeec0e96ad37a9a7103c3f57c3c86','specialization':'aad3dff012c6e2880ed106a918fa395ba8803a1b587e8118b1d8851fae1213e6','independent_required_formulas':'31f0e9daef2cb95590c6ba9259dd550bb272b8bd023bf28428ee2e7a46145168','Gamma2_source_plan':'dffc6902e5ccc778bbc5aa40575011fd28e6f4c2663120a75f9fe6931e49206f','stage2_syntax':'c5229a1169975c53d04146391c99219ddc39342850e8993d12e4106aa9996816'}]
 positions=[None,None,{'C1_U':18676,'specialized_U':4047,'C1_PT':7457,'specialized_PT':1111,'C1_P0':7385,'specialized_P0':1065,'C1_Gamma2':6716,'specialized_Gamma2':396,'first_parameter_Well':6540,'second_parameter_Well':6672,'C1_output_exists27':6706,'source_inner_exists28':6700,'source_inner_domain28':6548,'source_output_well':6563,'source_full_union_filter':6691}]
 def source_check(z):
  get=at(z);assert z['format']==FORMATS[INDEX]and z['roots']==[EXPORT]
  assert z['parent_certificate_sha256']==OPS and z['source_pin']=='70cfd2c7fb18e49ac47d0e2ce9b578f4d3ef69943a8bad1efd72d167cea5ddfd'
  assert z['parent_files']=={'native97':opspath}
  assert z['source_pins']==sourcepins[INDEX]and z['source_positions']==positions[INDEX]
  assert len(z['templates'])==98 and z['templates'][:97]==ops['templates']and z['terms'][:len(ops['terms'])]==ops['terms']
  assert {k:get(j)for k,j in z['definitions'].items()}==exdefs
  r=z['templates'][-1];assert r['name']==EXPORT and r['parameters']==r['guards']==[]
  assert len(r['proof'])==1659 and r['endpoint']==len(r['proof'])-1 and get(r['output'])==SREQ and get(r['proof'][r['endpoint']]['formula'])==SREQ
  assert len(r['disequalities'])==27 and len({frozenset(x)for x in r['disequalities']})==27
  for a,b in r['disequalities']:assert z['terms'][a][0]==z['terms'][b][0]=='NUM'and z['terms'][a][1]!=z['terms'][b][1]
  return r
 root=source_check(c);source_seconds=time.monotonic()-START
 checker=W/'lanes/logical-basis/bb195-metatheory/check-native-library-q218.py';assert sha(checker)=='b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750'
 nr=W/'lanes/equality-seed/full-q-n-calculus/review_native_implication_transport.py';assert sha(nr)=='e5c1ef4a68cd35245203af5062dd8320c0f258728b2aeda5e680889bd71e934e'
 setup=[]
 for st in ast.parse(checker.read_text()).body:
  if isinstance(st,ast.Assign)and isinstance(st.targets[0],ast.Tuple):break
  setup.append(st)
 ne={'__file__':str(checker)};exec(compile(ast.Module(body=setup,type_ignores=[]),str(checker),'exec'),ne);replay=ne['ns']['replay']
 nt=time.monotonic();parent,_,_,parentcounts=replay(ops);done,_,_,counts=replay(c);native_seconds=time.monotonic()-nt
 assert len(parent)==97 and len(done)==98 and not counts.get('CODE_ALIAS_R00',0)
 seen=set();todo=[(EXPORT,root['endpoint'])];rules=Counter()
 while todo:
  name,j=todo.pop()
  if(name,j)in seen:continue
  seen.add((name,j));r=done[name]['proof'][j];kind=r['rule'];a=r['args'];rules[kind]+=1
  if kind=='CALL':todo.append((a[0],done[a[0]]['endpoint']))
  elif kind=='MP':todo.extend((name,k)for k in a)
  elif kind=='GEN':todo.append((name,a[1]))
  else:assert kind in('R8','H1','H2','H3','H4','H5','H6','SYM','GATE_Q218')
 assert {j for n,j in seen if n==EXPORT}==set(range(len(root['proof'])))
 # Check every concrete freshness premise instantiated in the new root.
 ct=c['terms'];pool={tuple(t):j for j,t in enumerate(ct)};rootne={frozenset(x)for x in root['disequalities']};guarduses=[]
 for j,r in enumerate(root['proof']):
  if r['rule']!='CALL':continue
  name,args,orders=r['args'];callee=done[name];mapping=dict(zip(callee['parameters'],args))
  @lru_cache(None)
  def inst(i):
   if i in mapping:return mapping[i]
   t=ct[i];return pool[(t[0],inst(t[1]),inst(t[2]))]if t[0]in('I','Q','R','E')else i
  for a,b in callee['disequalities']:
   a,b=inst(a),inst(b);assert frozenset((a,b))in rootne and ct[a][0]==ct[b][0]=='NUM'and ct[a][1]!=ct[b][1];guarduses.append([j,ct[a][1],ct[b][1]])
 assert guarduses and {frozenset((pool[('NUM',a)],pool[('NUM',b)]))for _,a,b in guarduses}==rootne
 negatives=[]
 def reject(label,fn):
  budget()
  try:fn()
  except(AssertionError,KeyError,IndexError,ValueError,TypeError):negatives.append(label)
  else:raise AssertionError('corruption accepted '+label)
 def bad(label,edit,check=source_check):
  z=copy.deepcopy(c);edit(z);reject(label,lambda:check(z))
 sn='SourceOutputExists27';tn='TargetOutputExists22';wn='SourceOutputWell27_23';fn='SourceFullUnionFilter'
 bad('wrong actual parent pin',lambda z:z.__setitem__('parent_certificate_sha256','0'*64))
 bad('source endpoint exchanged',lambda z:z['definitions'].__setitem__(sn,z['definitions'][tn]))
 bad('target endpoint exchanged',lambda z:z['definitions'].__setitem__(tn,z['definitions'][sn]))
 bad('filter replaced by Well',lambda z:z['definitions'].__setitem__(fn,z['definitions'][wn]))
 bad('Well replaced by filter',lambda z:z['definitions'].__setitem__(wn,z['definitions'][fn]))
 bad('wrong raw Gamma position',lambda z:z['source_positions'].__setitem__('C1_Gamma2',6756))
 bad('unconditional output-existential overclaim',lambda z:z['templates'][-1].__setitem__('output',z['definitions'][tn]))
 for label,edit in[
  ('missing all freshness guards',lambda z:z['templates'][-1].__setitem__('disequalities',[])),
  ('one consumed guard removed',lambda z:z['templates'][-1]['disequalities'].pop(0)),
  ('unpaid ALPHA rule',lambda z:z['templates'][-1]['proof'][0].__setitem__('rule','ALPHA')),
  ('unpaid SUBST rule',lambda z:z['templates'][-1]['proof'][0].__setitem__('rule','SUBST')),
  ('open HYP rule',lambda z:z['templates'][-1]['proof'][0].__setitem__('rule','HYP')),
  ('arbitrary IMPORT_COMPONENT',lambda z:z['templates'][-1]['proof'][0].__setitem__('rule','IMPORT_COMPONENT')),
  ('circular CALL',lambda z:next(r for r in z['templates'][-1]['proof']if r['rule']=='CALL')['args'].__setitem__(0,EXPORT)),
  ('future MP',lambda z:next(r for r in z['templates'][-1]['proof']if r['rule']=='MP')['args'].__setitem__(0,len(root['proof']))),
  ('wrong GEN variable',lambda z:next(r for r in z['templates'][-1]['proof']if r['rule']=='GEN')['args'].__setitem__(0,pool[('NUM',1)])),
  ('wrong root conclusion',lambda z:z['templates'][-1].__setitem__('output',z['definitions'][sn])),
  ('missing consumed proof row',lambda z:z['templates'][-1]['proof'].pop(0))]:bad(label,edit,replay)
 def equal(a,b):assert a==b
 intersection=AND(APP(20,6,7),APP(22,6,7))
 wrong_filter=AD(6,AD(7,IFF(APP(27,6,7),AND(APP(17,6,7),intersection))))
 noambient=AD(6,AD(7,IFF(APP(27,6,7),union)))
 reject('union filter changed to Gamma3 intersection',lambda:equal(FILTER,wrong_filter))
 reject('outside App17 factor removed',lambda:equal(FILTER,noambient))
 reject('second parameter Well replaced by first',lambda:equal(w2,w1))
 reject('second parameter domain31 replaced by domain12',lambda:equal(d31,D(12)))
 reject('target support domain23 omitted',lambda:equal(TGT,EX(23,AND(WELL(27,23),FILTER))))
 reject('second parameter prematurely renamed3',lambda:equal(FILTER,sub(FILTER,22,3)))
 reject('early output row27-to22 captures parameter22',lambda:equal(free(ED(27,TGT)),free(EARLY)))
 bad('second Well declaration omitted',lambda z:z['definitions'].pop('RetainedSecondParameterWell3_31'))
 reject('output binder changed without bound occurrences',lambda:equal(T3,EX(22,SB3)))
 badW=ED(22,ED(23,AND(WELL(27,23),F22)))
 badD=EX(22,AND(D(27),target_inner))
 badF=ED(22,ED(23,AND(WELL(22,23),F3)))
 reject('output Well left at old row27',lambda:equal(T3,badW))
 reject('output domain left at old row27',lambda:equal(T3,badD))
 reject('output App left at old row27',lambda:equal(T3,badF))
 reject('parameter3 changed together with output',lambda:equal(T3,sub(T3,3,22)))
 reject('output support23 changed prematurely',lambda:equal(T3,ED(22,ED(28,AND(WELL(22,28),F22)))))
 reject('target union changed to intersection',lambda:equal(F22,sub(sub(wrong_filter,22,3),27,22)))
 budget()
 provenance={k:c[k]for k in('parent_q219_library_sha256','pure_adapter_sha256')if k in c}
 assert all(ops.get(k)==v for k,v in provenance.items())
 report.update(status='INDEPENDENT_OLD_OUTPUT_GAMMA2_OUTPUT_ROW_NATIVE_PASS',prior_attempt={'result':'Source-only check stopped before native replay: plan LocalStage3SourceBody is the negated typed body, not the positive existential body. Diagnostic independently established exact NEG(SB3), with required arrow and whole intermediate unchanged.','failed_source_seconds':0.4033252999652177,'diagnostic_process_seconds':1.5483797,'failed_reviewer_sha256':sha(HERE/'review_gamma2_stage3.py'),'failed_receipt_sha256':sha(HERE/'gamma2-stage3-review.json')},certificate_sha256=PINS[INDEX][1],exact_export=EXPORT,source_contracts_sha256=inputs['contracts']['sha256'],source_reconstruction_sha256=sha(src),source_inputs=g['inputs'],inputs=inputs,exact_arrow='ExistsD27(ExistsD23(Well27,23 AND full union filter for parameters20/3)) -> ExistsD22(ExistsD23(Well22,23 AND the full filter with output27 changed22))',free_labels=[1,3,17,20],raw_source_relation_parameters=[[20,12],[22,31]],source_output_witnesses=[27,23],target_output_witnesses=[22,23],fresh_output22_absent_from_source_body=True,all_bound_output27_occurrences_renamed=True,parameter3_literal_retained=True,output_support23_retained=True,later_output_row_change_requires_parameter22_renamed_first=True,native_checker_sha256=sha(checker),native_row_semantics_sha256=sha(nr),native={'templates':len(done),'stored_rows':sum(len(v['proof'])for v in done.values()),'root_rows':len(root['proof']),'root_rows_reachable':sum(n==EXPORT for n,j in seen),'reachable_rows':len(seen),'reachable_templates':len({n for n,j in seen}),'reachable_rules':dict(rules),'root_literal_guards':len(rootne),'root_guard_instantiations':len(guarduses),'all_root_guards_consumed':True,'native97_replayed_separately':True},source_negative_controls=sc['negative'],proof_negative_controls=negatives,inherited_provenance_fields=provenance,metadata_note='Any inherited q219/adapter provenance fields match the actual native97 parent; they are not extra theorem premises.',timing={'source_seconds':source_seconds,'native_positive_seconds':native_seconds,'aggregate_seconds':time.monotonic()-START},independence_disclosure='Reviewer authored the independent source contract reader and did not author either candidate native certificate or its native97 parent.',scope='Only standalone Gamma2 output-row27-to22 arrow. Source parameter3 and output support23 retained, with full App17 AND union(App20,App3), all domains and Well. Parameter3 makes22 fresh throughout the selected output body; every bound output27 occurrence changes22. Raw C1/C2 source ancestry and earlier aligned contexts independently reconstructed as syntax only, without earlier theorem premises or producer imports. Native97 and candidate proof replayed; no full Gamma2/P0/PT/U, theory, machine or kernel claim; root acceptance is separate.')
try:run()
except Exception as e:report.update(status='BOUNDED_NATIVE_REVIEW_FAILED_NOT_ACCEPTED',error=repr(e),traceback=traceback.format_exc(limit=8),elapsed_seconds=time.monotonic()-START)
raw=(json.dumps(report,indent=2)+'\n').encode();assert len(raw)<3*1048576
with OUT.open('xb')as f:f.write(raw)
print(json.dumps({k:v for k,v in report.items()if k not in('inputs','source_inputs','source_negative_controls')},indent=2))
