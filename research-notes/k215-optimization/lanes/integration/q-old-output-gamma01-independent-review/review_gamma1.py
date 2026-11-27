"""Independent native proof audit for one exact old-output support existential."""
from pathlib import Path
from functools import lru_cache
from collections import Counter
from datetime import datetime,timezone
import ast,copy,hashlib,json,time,traceback
INDEX=1
START=time.monotonic();HERE=Path(__file__).resolve().parent;W=HERE.parents[2];OUT=HERE/f'gamma{INDEX}-review.json';assert not OUT.exists()
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
report={'utc':datetime.now(timezone.utc).isoformat(),'reviewer_sha256':sha(Path(__file__)),'gamma':INDEX}
OPS='65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c'
PINS=[('lanes/integration/q-old-output-gamma0/native-old-output-gamma0-support28-to23-certificate.json','77a0897c41f865f296822738b47eea7c069c1c460abe6b1b1459dfc99f62ff07'),('lanes/integration/q-old-output-gamma1/native-old-output-gamma1-inner-support-certificate.json','78ee70efa022c13a424a755e7523cb5d9876d795ec285109b51cdea08057afcb')]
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
 sc=env['source_only']();g=sc['g'];ts=g['t'];mk=g['mk'];I=g['I'];NEG=g['NEG'];free=g['fv'];labels=g['labels'];N=g['N'];pair=g['im'];expected=sc['expected'];key=f'Gamma{INDEX}';SRC=expected[key+'Source'];TGT=expected[key+'Target'];REQ=expected[key+'RequiredArrow'];assert REQ==I(SRC,TGT)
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
 MAPS=[{'Gamma0Stage1Source':'Source','Gamma0Stage1Target':'Target','Gamma0Stage1RequiredArrow':'RequiredArrow','Gamma0FilterFixed27_20':'FilterFixed','Gamma0SourceParameterGuard':'ParameterWellRetained','Gamma0SourceOutputDomain':'SourceDomain','Gamma0TargetOutputDomain':'TargetDomain','Gamma0SourceOutputWell':'SourceWell','Gamma0TargetOutputWell':'TargetWell','Gamma0Source':'FullSourceClause','Gamma0Target':'FullSpecializedTargetClause'}, {'OriginalGamma1_6649':'FullSourceClause','UltimateGamma1_329':'FullSpecializedTargetClause','SourceInnerExists28':'Source','TargetInnerExists23':'Target','FullNegativeFilter':'FilterFixed','SourceWell27_28':'SourceWell','TargetWell27_23':'TargetWell','SourceDomain28':'SourceDomain','TargetDomain23':'TargetDomain'}]
 exdefs={name:expected[key+suffix]for name,suffix in MAPS[INDEX].items()}
 if INDEX==1:exdefs.update(SourceNegatedTypedBody=NEG(expected[key+'SourceExistentialBody']),TargetNegatedTypedBody=NEG(expected[key+'TargetExistentialBody']))
 FORMATS=['native-old-output-gamma0-inner-support-v1','native-old-output-gamma1-inner-support28-to23-v1'];EXPORT=f'oldOutputGamma{INDEX}InnerSupport28To23'
 sourcepins=[{'required':'31f0e9daef2cb95590c6ba9259dd550bb272b8bd023bf28428ee2e7a46145168','raw_C1':'4ff4d4064fb41f21e6b4ca360881751c964aeec0e96ad37a9a7103c3f57c3c86'},{'C1_witness':'4ff4d4064fb41f21e6b4ca360881751c964aeec0e96ad37a9a7103c3f57c3c86','specialization':'aad3dff012c6e2880ed106a918fa395ba8803a1b587e8118b1d8851fae1213e6','independent_required_formulas':'31f0e9daef2cb95590c6ba9259dd550bb272b8bd023bf28428ee2e7a46145168'}]
 positions=[{'U':18676,'output_PT':7457,'P0':7385,'Gamma0':6617,'ultimate_specialized_Gamma0':297},{'C1_U':18676,'specialized_U':4047,'C1_PT':7457,'specialized_PT':1111,'C1_P0':7385,'specialized_P0':1065,'C1_Gamma1':6649,'specialized_Gamma1':329,'C1_output_exists27':6644,'source_inner_exists28':6638,'source_inner_domain28':6548,'source_output_well':6563,'source_full_negative_filter':6629}]
 if INDEX==1:
  ar=g['ar'];assert ar(6638)==SRC and ar(6548)==expected[key+'SourceDomain']and ar(6563)==expected[key+'SourceWell']and ar(6629)==expected[key+'FilterFixed']
  assert ar(6644)==g['ED'](27,SRC)
 def source_check(z):
  get=at(z);assert z['format']==FORMATS[INDEX]and z['roots']==[EXPORT]
  assert z['parent_certificate_sha256']==OPS and z['source_pin']=='70cfd2c7fb18e49ac47d0e2ce9b578f4d3ef69943a8bad1efd72d167cea5ddfd'
  if INDEX==1:assert z['parent_files']=={'native97':opspath}
  assert z['source_pins']==sourcepins[INDEX]and z['source_positions']==positions[INDEX]
  assert len(z['templates'])==98 and z['templates'][:97]==ops['templates']and z['terms'][:len(ops['terms'])]==ops['terms']
  assert {k:get(j)for k,j in z['definitions'].items()}==exdefs
  r=z['templates'][-1];assert r['name']==EXPORT and r['parameters']==r['guards']==[]
  assert len(r['proof'])==[1432,1440][INDEX]and r['endpoint']==len(r['proof'])-1 and get(r['output'])==REQ and get(r['proof'][r['endpoint']]['formula'])==REQ
  assert len(r['disequalities'])==25 and len({frozenset(x)for x in r['disequalities']})==25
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
 sn='Gamma0Stage1Source'if INDEX==0 else'SourceInnerExists28';tn='Gamma0Stage1Target'if INDEX==0 else'TargetInnerExists23';wn='Gamma0SourceOutputWell'if INDEX==0 else'SourceWell27_28';fn='Gamma0FilterFixed27_20'if INDEX==0 else'FullNegativeFilter'
 bad('wrong actual parent pin',lambda z:z.__setitem__('parent_certificate_sha256','0'*64))
 bad('source endpoint exchanged',lambda z:z['definitions'].__setitem__(sn,z['definitions'][tn]))
 bad('target endpoint exchanged',lambda z:z['definitions'].__setitem__(tn,z['definitions'][sn]))
 bad('filter replaced by Well',lambda z:z['definitions'].__setitem__(fn,z['definitions'][wn]))
 bad('Well replaced by filter',lambda z:z['definitions'].__setitem__(wn,z['definitions'][fn]))
 bad('wrong raw Gamma position',lambda z:z['source_positions'].__setitem__('Gamma0'if INDEX==0 else'C1_Gamma1',[6649,6617][INDEX]))
 bad('unconditional existential overclaim',lambda z:z['templates'][-1].__setitem__('output',z['definitions'][tn]))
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
 budget()
 provenance={k:c[k]for k in('parent_q219_library_sha256','pure_adapter_sha256')if k in c}
 assert all(ops.get(k)==v for k,v in provenance.items())
 report.update(status='INDEPENDENT_OLD_OUTPUT_GAMMA_SUPPORT_NATIVE_PASS',certificate_sha256=PINS[INDEX][1],exact_export=EXPORT,source_contracts_sha256=inputs['contracts']['sha256'],source_reconstruction_sha256=sha(src),source_inputs=g['inputs'],inputs=inputs,exact_arrow=f'ExistsD28(Well27,28 AND Gamma{INDEX} full filter) -> ExistsD23(Well27,23 AND the same full filter)',free_labels=[1,17,20,27],native_checker_sha256=sha(checker),native_row_semantics_sha256=sha(nr),native={'templates':len(done),'stored_rows':sum(len(v['proof'])for v in done.values()),'root_rows':len(root['proof']),'root_rows_reachable':sum(n==EXPORT for n,j in seen),'reachable_rows':len(seen),'reachable_templates':len({n for n,j in seen}),'reachable_rules':dict(rules),'root_literal_guards':len(rootne),'root_guard_instantiations':len(guarduses),'all_root_guards_consumed':True,'native97_replayed_separately':True},source_negative_controls=sc['negative'],proof_negative_controls=negatives,inherited_provenance_fields=provenance,metadata_note='Any inherited q219/adapter provenance fields match the actual native97 parent; they are not extra theorem premises.',timing={'source_seconds':source_seconds,'native_positive_seconds':native_seconds,'aggregate_seconds':time.monotonic()-START},independence_disclosure='Reviewer authored the independent source contract reader and did not author either candidate native certificate or its native97 parent.',scope='One exact inner existential support change only. All native dependencies and consumed guards were replayed. No producer imports, alpha-equivalence inference, full Gamma, P0/PT/U, intended-theory, machine or kernel claim; root acceptance is separate.')
try:run()
except Exception as e:report.update(status='BOUNDED_NATIVE_REVIEW_FAILED_NOT_ACCEPTED',error=repr(e),traceback=traceback.format_exc(limit=8),elapsed_seconds=time.monotonic()-START)
raw=(json.dumps(report,indent=2)+'\n').encode();assert len(raw)<3*1048576
with OUT.open('xb')as f:f.write(raw)
print(json.dumps({k:v for k,v in report.items()if k not in('inputs','source_inputs','source_negative_controls')},indent=2))
