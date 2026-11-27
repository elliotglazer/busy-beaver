"""Independent native proof audit for old-output Gamma0 parameter-row universal."""
from pathlib import Path
from functools import lru_cache
from collections import Counter
from datetime import datetime,timezone
import ast,copy,hashlib,json,time,traceback
INDEX=0
START=time.monotonic();HERE=Path(__file__).resolve().parent;W=HERE.parents[2];OUT=HERE/'gamma0-stage4-review.json';assert not OUT.exists()
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
report={'utc':datetime.now(timezone.utc).isoformat(),'reviewer_sha256':sha(Path(__file__)),'gamma':INDEX}
OPS='65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c'
PINS=[('lanes/integration/q-old-output-gamma0/native-old-output-gamma0-parameter-row20-to12-certificate.json','4c831ea5138e0c446c4bfae9835584eeb68159ba5d0e7b3d798f38556e71c604'),('lanes/integration/q-old-output-gamma1/native-old-output-gamma1-output-row-certificate.json','0c12391ac04771a876151219c81043bca8d97a3b11ac1bc5c033d657350563db')]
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
 sc=env['source_only']();g=sc['g'];ts=g['t'];mk=g['mk'];I=g['I'];NEG=g['NEG'];free=g['fv'];labels=g['labels'];N=g['N'];pair=g['im'];expected=sc['expected'];key='Gamma0';S1SRC=expected[key+'Source'];S1TGT=expected[key+'Target'];ED=g['ED'];EX=g['EX'];AND=g['AND'];AD=g['AD'];APP=g['APP'];WELL=g['WELL'];D=g['D'];IFF=g['IFF'];sub=g['sub']
 SRC=ED(27,S1TGT);_,body27=g['ex'](SRC);assert 22 not in labels(body27)
 body22=sub(body27,27,22);TGT=EX(22,body22);REQ=I(SRC,TGT)
 sourcefilter=expected[key+'FilterFixed'];targetfilter=AD(6,AD(7,IFF(APP(22,6,7),AND(APP(17,6,7),APP(20,6,7)))))
 assert SRC==ED(27,ED(23,AND(WELL(27,23),sourcefilter)))
 assert TGT==ED(22,ED(23,AND(WELL(22,23),targetfilter)))
 assert sub(body22,22,27)==body27 and free(SRC)==free(TGT)=={1,17,20}
 assert sub(sourcefilter,27,22)==targetfilter and sub(D(23),27,22)==D(23)
 # Continue only syntactic lexical alignment to the actual specialized C2 clause.
 p12=AD(12,I(WELL(20,12),TGT));_,b12=g['q'](p12);assert 21 not in labels(b12)
 p21=g['Q'](21,sub(b12,12,21));outer=AD(20,p21);_,b20=g['q'](outer);assert 12 not in labels(b20)
 assert g['Q'](12,sub(b20,20,12))==expected['Gamma0FullSpecializedTargetClause']
 O1,O2=SRC,TGT;A3=I(D(12),I(WELL(20,12),O2));assert 21 not in labels(A3)
 A3target=sub(A3,12,21);SRC=g['Q'](12,A3);TGT=g['Q'](21,A3target);REQ=I(SRC,TGT)
 assert A3target==I(D(21),I(WELL(20,21),O2))and sub(O2,12,21)==O2
 assert sub(A3target,21,12)==A3 and free(SRC)==free(TGT)=={1,17,20}
 assert SRC==p12 and TGT==p21
 S3SRC,S3TGT=SRC,TGT;A4=I(D(20),S3TGT);assert 12 not in labels(A4)
 A4target=sub(A4,20,12);SRC=g['Q'](20,A4);TGT=g['Q'](12,A4target);REQ=I(SRC,TGT)
 O2target=sub(O2,20,12);filter12=sub(targetfilter,20,12)
 assert TGT==expected['Gamma0FullSpecializedTargetClause']and TGT==g['cr'](297)
 assert A4target==I(D(12),AD(21,I(WELL(12,21),O2target)))
 assert O2target==ED(22,ED(23,AND(WELL(22,23),filter12)))
 assert filter12==AD(6,AD(7,IFF(APP(22,6,7),AND(APP(17,6,7),APP(12,6,7)))))
 assert sub(A4target,12,20)==A4 and free(SRC)==free(TGT)=={1,17}
 assert sub(D(21),20,12)==D(21)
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
 stage2=load('stage2_syntax','lanes/integration/q-old-output-gamma0/native-old-output-gamma0-row27-to22-certificate.json','0e154faa7ee275fa60b45fda0e505b43e5f69729a454e026ec5c7ed1041a2642')
 assert at(stage2)(stage2['definitions']['Gamma0Stage2Target'])==O2 and g['im'](at(stage2)(stage2['templates'][-1]['output']))[1]==O2
 stage3=load('stage3_syntax','lanes/integration/q-old-output-gamma0/native-old-output-gamma0-parameter-support12-to21-certificate.json','1f7bc47fcf9432b249205d4b6e40c181f57a5cb473d187c3c0b5ddc22d133fb5')
 assert at(stage3)(stage3['definitions']['Gamma0Stage3Target'])==S3TGT and g['im'](at(stage3)(stage3['templates'][-1]['output']))[1]==S3TGT
 exdefs={'Gamma0Stage1Source':S1SRC,'Gamma0Stage1Target':S1TGT,'Gamma0Stage1RequiredArrow':expected[key+'RequiredArrow'],'Gamma0FilterFixed27_20':sourcefilter,'Gamma0SourceParameterGuard':expected[key+'ParameterWellRetained'],'Gamma0SourceOutputDomain':expected[key+'SourceDomain'],'Gamma0TargetOutputDomain':expected[key+'TargetDomain'],'Gamma0SourceOutputWell':expected[key+'SourceWell'],'Gamma0TargetOutputWell':expected[key+'TargetWell'],'Gamma0Source':expected[key+'FullSourceClause'],'Gamma0Target':expected[key+'FullSpecializedTargetClause'],'Gamma0Stage2Source':O1,'Gamma0Stage2Target':O2,'Gamma0Stage2RequiredArrow':I(O1,O2),'Gamma0Stage3Source':S3SRC,'Gamma0Stage3Target':S3TGT,'Gamma0Stage3RequiredArrow':I(S3SRC,S3TGT),'Gamma0Stage4Source':SRC,'Gamma0Stage4Target':TGT,'Gamma0Stage4RequiredArrow':REQ}
 for suffix,j in [('Source',SRC),('Target',TGT),('RequiredArrow',REQ)]:assert sc['pr'](sc['pd']['roots']['Gamma0Stage4'+suffix])==j
 FORMATS=['native-old-output-gamma0-parameter-row-v1','unused'];EXPORT='oldOutputGamma0ParameterRow20To12'
 sourcepins=[{'required':'31f0e9daef2cb95590c6ba9259dd550bb272b8bd023bf28428ee2e7a46145168','raw_C1':'4ff4d4064fb41f21e6b4ca360881751c964aeec0e96ad37a9a7103c3f57c3c86'},{'C1_witness':'4ff4d4064fb41f21e6b4ca360881751c964aeec0e96ad37a9a7103c3f57c3c86','specialization':'aad3dff012c6e2880ed106a918fa395ba8803a1b587e8118b1d8851fae1213e6','independent_required_formulas':'31f0e9daef2cb95590c6ba9259dd550bb272b8bd023bf28428ee2e7a46145168'}]
 sourcepins[0].update(raw_C2='ca1fa0f1cd297eeab4814eeeb9a2a0543fc9a48359e423737a4147c50411cbad',specialization='aad3dff012c6e2880ed106a918fa395ba8803a1b587e8118b1d8851fae1213e6')
 positions=[{'U':18676,'output_PT':7457,'P0':7385,'Gamma0':6617,'ultimate_specialized_Gamma0':297},{'C1_U':18676,'specialized_U':4047,'C1_PT':7457,'specialized_PT':1111,'C1_P0':7385,'specialized_P0':1065,'C1_Gamma1':6649,'specialized_Gamma1':329,'C1_output_exists27':6644,'source_inner_exists28':6638,'source_inner_domain28':6548,'source_output_well':6563,'source_full_negative_filter':6629}]
 positions[0].update(specialized_U=4047,specialized_PT=1111,specialized_P0=1065,specialized_Gamma0=297)
 if INDEX==1:
  ar=g['ar'];assert ar(6638)==S1SRC and ar(6548)==expected[key+'SourceDomain']and ar(6563)==expected[key+'SourceWell']and ar(6629)==expected[key+'FilterFixed']
  assert ar(6644)==g['ED'](27,S1SRC)
 def source_check(z):
  get=at(z);assert z['format']==FORMATS[INDEX]and z['roots']==[EXPORT]
  assert z['parent_certificate_sha256']==OPS and z['source_pin']=='70cfd2c7fb18e49ac47d0e2ce9b578f4d3ef69943a8bad1efd72d167cea5ddfd'
  assert 'parent_files'not in z
  assert z['changed_lexical_binder']==[20,12]and z['free_labels']==[1,17]
  assert z['source_pins']==sourcepins[INDEX]and z['source_positions']==positions[INDEX]
  assert len(z['templates'])==98 and z['templates'][:97]==ops['templates']and z['terms'][:len(ops['terms'])]==ops['terms']
  assert {k:get(j)for k,j in z['definitions'].items()}==exdefs
  r=z['templates'][-1];assert r['name']==EXPORT and r['parameters']==r['guards']==[]
  assert len(r['proof'])==1731 and r['endpoint']==len(r['proof'])-1 and get(r['output'])==REQ and get(r['proof'][r['endpoint']]['formula'])==REQ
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
 sn='Gamma0Stage4Source';tn='Gamma0Stage4Target';wn='Gamma0SourceParameterGuard';fn='Gamma0FilterFixed27_20'
 bad('wrong actual parent pin',lambda z:z.__setitem__('parent_certificate_sha256','0'*64))
 bad('source endpoint exchanged',lambda z:z['definitions'].__setitem__(sn,z['definitions'][tn]))
 bad('target endpoint exchanged',lambda z:z['definitions'].__setitem__(tn,z['definitions'][sn]))
 bad('filter replaced by Well',lambda z:z['definitions'].__setitem__(fn,z['definitions'][wn]))
 bad('Well replaced by filter',lambda z:z['definitions'].__setitem__(wn,z['definitions'][fn]))
 bad('wrong raw Gamma position',lambda z:z['source_positions'].__setitem__('Gamma0'if INDEX==0 else'C1_Gamma1',[6649,6617][INDEX]))
 bad('unconditional universal target overclaim',lambda z:z['templates'][-1].__setitem__('output',z['definitions'][tn]))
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
 reject('source body loses D20',lambda:equal(A4,S3TGT))
 reject('target parameter domain21 removed',lambda:equal(A4target,I(D(12),g['Q'](21,I(WELL(12,21),O2target)))))
 reject('target parameter Well retains row20',lambda:equal(A4target,I(D(12),AD(21,I(WELL(20,21),O2target)))))
 reject('target output filter retains parameter20',lambda:equal(O2target,O2))
 reject('positive parameter App12 becomes negative',lambda:equal(filter12,AD(6,AD(7,IFF(APP(22,6,7),AND(APP(17,6,7),NEG(APP(12,6,7))))))))
 reject('parameter row captures support21',lambda:equal(TGT,g['Q'](21,sub(A4,20,21))))
 reject('unpaid nearby alpha-equivalent target',lambda:equal(TGT,g['Q'](13,sub(A4,20,13))))
 reject('source replaced by original unaligned Gamma0',lambda:equal(SRC,expected[key+'FullSourceClause']))
 bad('stage3 introduced as an extra theorem premise',lambda z:z.__setitem__('parent_files',{'stage3':'lanes/integration/q-old-output-gamma0/native-old-output-gamma0-parameter-support12-to21-certificate.json'}))
 budget()
 provenance={k:c[k]for k in('parent_q219_library_sha256','pure_adapter_sha256')if k in c}
 assert all(ops.get(k)==v for k,v in provenance.items())
 report.update(status='INDEPENDENT_OLD_OUTPUT_GAMMA0_PARAMETER_ROW_NATIVE_PASS',certificate_sha256=PINS[INDEX][1],exact_export=EXPORT,source_contracts_sha256=inputs['contracts']['sha256'],source_reconstruction_sha256=sha(src),source_inputs=g['inputs'],inputs=inputs,exact_arrow='AllD20(stage3 target) -> literal specialized Gamma0_297',free_labels=[1,17],stage=4,stage1_theorem_assumed=False,stage2_theorem_assumed=False,stage3_theorem_assumed=False,body_target12_fresh=True,target_is_literal_specialized297=True,parameter_support21_preserved=True,native_checker_sha256=sha(checker),native_row_semantics_sha256=sha(nr),native={'templates':len(done),'stored_rows':sum(len(v['proof'])for v in done.values()),'root_rows':len(root['proof']),'root_rows_reachable':sum(n==EXPORT for n,j in seen),'reachable_rows':len(seen),'reachable_templates':len({n for n,j in seen}),'reachable_rules':dict(rules),'root_literal_guards':len(rootne),'root_guard_instantiations':len(guarduses),'all_root_guards_consumed':True,'native97_replayed_separately':True},source_negative_controls=sc['negative'],proof_negative_controls=negatives,inherited_provenance_fields=provenance,metadata_note='Any inherited q219/adapter provenance fields match the actual native97 parent; they are not extra theorem premises.',timing={'source_seconds':source_seconds,'native_positive_seconds':native_seconds,'aggregate_seconds':time.monotonic()-START},independence_disclosure='Reviewer authored the independent source contract reader and did not author either candidate native certificate or its native97 parent.',scope='One exact parameter-row universal20-to12 change only. Source is the syntactic AllD20 context around the independently reconstructed stage3 target; endpoint is literal specialized Gamma0_297 with the positive parameter filter. No intermediate theorem is assumed and the original full Gamma0 implication is not claimed. All native dependencies and consumed guards were replayed. No producer imports, alpha-equivalence inference, full Gamma, P0/PT/U, intended-theory, machine or kernel claim; root acceptance is separate.')
try:run()
except Exception as e:report.update(status='BOUNDED_NATIVE_REVIEW_FAILED_NOT_ACCEPTED',error=repr(e),traceback=traceback.format_exc(limit=8),elapsed_seconds=time.monotonic()-START)
raw=(json.dumps(report,indent=2)+'\n').encode();assert len(raw)<3*1048576
with OUT.open('xb')as f:f.write(raw)
print(json.dumps({k:v for k,v in report.items()if k not in('inputs','source_inputs','source_negative_controls')},indent=2))
