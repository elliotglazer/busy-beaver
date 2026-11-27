"""Independent native proof audit for the exact old-output Gamma3 output-row existential."""
from pathlib import Path
from functools import lru_cache
from collections import Counter
from datetime import datetime,timezone
import ast,copy,hashlib,json,time,traceback
INDEX=3
START=time.monotonic();HERE=Path(__file__).resolve().parent;W=HERE.parents[2];OUT=HERE/'gamma3-stage3-review.json';assert not OUT.exists()
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
report={'utc':datetime.now(timezone.utc).isoformat(),'reviewer_sha256':sha(Path(__file__)),'gamma':INDEX}
OPS='65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c'
PINS=[None,None,None,('lanes/integration/q-old-output-gamma3/native-old-output-gamma3-output-row27-to22-certificate.json','acb1cd7fcbe8391825166b8d6ebc6718365d7f2dd81fe8ca52330d92a04048c6')]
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
 RAW=g['ca'][3];ULTIMATE=g['cb'][3];assert RAW==g['ar'](6756)and ULTIMATE==g['cr'](436)
 _,d20,j=alld(RAW,20);_,d12,j=alld(j,12);w1,j=pair(j)
 _,d22,j=alld(j,22);_,d31,j=alld(j,31);w2,packet=pair(j)
 assert [d20,d12,d22,d31]==[D(20),D(12),D(22),D(31)]and w1==WELL(20,12)and w2==WELL(22,31)
 _,d27,SRC=exd(packet,27);_,d28,payload=exd(SRC,28);ow,fil=both(payload)
 assert d27==D(27)and d28==D(28)and ow==WELL(27,28)
 intersection=AND(APP(20,6,7),APP(22,6,7))
 FILTER=AD(6,AD(7,IFF(APP(27,6,7),AND(APP(17,6,7),intersection))))
 assert fil==FILTER and SRC==ED(28,AND(WELL(27,28),FILTER))
 _,B28=g['ex'](SRC);assert 23 not in labels(B28);B23=sub(B28,28,23);TGT=EX(23,B23);REQ=I(SRC,TGT)
 assert TGT==ED(23,AND(WELL(27,23),FILTER))and sub(B23,23,28)==B28 and sub(FILTER,28,23)==FILTER
 assert free(SRC)==free(TGT)==free(FILTER)=={1,17,20,22,27}
 _,_,j=alld(ULTIMATE,12);_,_,j=alld(j,21);tw1,j=pair(j)
 _,_,j=alld(j,3);_,_,j=alld(j,14);tw2,j=pair(j)
 assert tw1==WELL(12,21)and tw2==WELL(3,14)
 _,_,j=exd(j,22);_,_,j=exd(j,23);tw,tf=both(j)
 target_tail=AND(APP(12,6,7),APP(3,6,7))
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
 # Reconstruct all later source contracts as syntax only, never as premises.
 def RP(a,b,body):return AD(a,AD(b,I(WELL(a,b),body)))
 def alpha_syntax(form,a,b,kind):
  if kind=='EX':u,body=g['ex'](form);ctor=EX
  else:u,body=g['q'](form);ctor=g['Q']
  assert u==a and b not in labels(body)
  result=ctor(b,sub(body,a,b));assert free(result)==free(form)
  return result
 O1=ED(27,TGT)
 ST2=RP(22,31,O1);TT2=alpha_syntax(ST2,22,3,'ALL')
 assert TT2==RP(3,31,sub(O1,22,3))
 ST3=sub(O1,22,3);TT3=alpha_syntax(ST3,27,22,'EX')
 ST4=AD(31,I(WELL(3,31),TT3));TT4=alpha_syntax(ST4,31,14,'ALL')
 ST5=AD(12,I(WELL(20,12),AD(3,TT4)));TT5=alpha_syntax(ST5,12,21,'ALL')
 ST6=AD(20,TT5);TT6=alpha_syntax(ST6,20,12,'ALL');assert TT6==ULTIMATE
 exdefs={'Gamma3Source':RAW,'Gamma3Target':ULTIMATE,'Gamma3RequiredArrow':I(RAW,ULTIMATE),
 'Gamma3FullFilter27_20_22':FILTER,'Gamma3SourceOutputWell':WELL(27,28),
 'Gamma3TargetOutputWell':WELL(27,23),'Gamma3ParameterAWell':w1,'Gamma3ParameterBWell':w2,
 'RawC1P0_7385':g['ar'](7385),'SpecializedP0_1065':g['cr'](1065)}
 stages=[(SRC,TGT,RP(20,12,RP(22,31,O1))),(ST2,TT2,RP(20,12,TT2)),
 (ST3,TT3,RP(20,12,RP(3,31,TT3))),(ST4,TT4,RP(20,12,AD(3,TT4))),
 (ST5,TT5,ST6),(ST6,TT6,TT6)]
 assert RAW==RP(20,12,RP(22,31,ED(27,SRC)))
 for k,(a,b,cx)in enumerate(stages,1):
  exdefs[f'Gamma3Stage{k}Source']=a;exdefs[f'Gamma3Stage{k}Target']=b
  exdefs[f'Gamma3Stage{k}RequiredArrow']=I(a,b);exdefs[f'Gamma3AfterStage{k}']=cx
 plan=load('source_plan','lanes/integration/q-old-output-gamma3/source-formulas.json','fdb2a5beeaa12af8f3c1536ad30a541a8c1a01f0fce31aecb6ada18a2e2f9e02');pr=at(plan)
 for name,j in plan['roots'].items():assert pr(j)==exdefs[name],name
 assert set(plan['roots'])==set(exdefs)
 FORMAT='native-old-output-gamma3-output-row-v1';EXPORT='oldOutputGamma3OutputRow27To22'
 REQUIRED=I(ST3,TT3)
 assert free(ST3)==free(TT3)=={1,3,17,20}
 xa,xa_body=g['ex'](ST3);xb,xb_body=g['ex'](TT3)
 assert xa==27 and xb==22 and 22 not in labels(xa_body) and xb_body==sub(xa_body,27,22)
 assert sub(xb_body,22,27)==xa_body and 27 not in labels(TT3)
 F3=sub(FILTER,22,3);F22=sub(F3,27,22)
 source_inner=ED(23,AND(WELL(27,23),F3));target_inner=ED(23,AND(WELL(22,23),F22))
 assert ST3==ED(27,source_inner) and TT3==ED(22,target_inner)
 assert free(F3)=={1,3,17,20,27} and free(F22)=={1,3,17,20,22}
 sourcepins={'raw_C1':'4ff4d4064fb41f21e6b4ca360881751c964aeec0e96ad37a9a7103c3f57c3c86','raw_C2':'ca1fa0f1cd297eeab4814eeeb9a2a0543fc9a48359e423737a4147c50411cbad','specialization':'aad3dff012c6e2880ed106a918fa395ba8803a1b587e8118b1d8851fae1213e6','required':'31f0e9daef2cb95590c6ba9259dd550bb272b8bd023bf28428ee2e7a46145168'}
 positions={'raw_C1_U':18676,'output_PT':7457,'P0':7385,'Gamma3':6756,'specialized_U':4047,'specialized_PT':1111,'specialized_P0':1065,'specialized_Gamma3':436}
 def source_check(z):
  get=at(z);assert z['format']==FORMAT and z['roots']==[EXPORT]
  assert z['parent_certificate_sha256']==OPS and z['source_pin']=='70cfd2c7fb18e49ac47d0e2ce9b578f4d3ef69943a8bad1efd72d167cea5ddfd'
  assert 'parent_files' not in z # Native97 is embedded and actually replayed.
  assert z['source_pins']==sourcepins and z['source_positions']==positions
  assert z['changed_lexical_binder']==[27,22] and z['free_labels']==[1,3,17,20]
  assert len(z['templates'])==98 and z['templates'][:97]==ops['templates']and z['terms'][:len(ops['terms'])]==ops['terms']
  assert {k:get(j)for k,j in z['definitions'].items()}==exdefs
  r=z['templates'][-1];assert r['name']==EXPORT and r['parameters']==r['guards']==[]
  assert len(r['proof'])==1667 and r['endpoint']==len(r['proof'])-1 and get(r['output'])==REQUIRED and get(r['proof'][r['endpoint']]['formula'])==REQUIRED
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
 sn='Gamma3Stage3Source';tn='Gamma3Stage3Target';wn='Gamma3SourceOutputWell';fn='Gamma3FullFilter27_20_22'
 bad('wrong actual parent pin',lambda z:z.__setitem__('parent_certificate_sha256','0'*64))
 bad('source endpoint exchanged',lambda z:z['definitions'].__setitem__(sn,z['definitions'][tn]))
 bad('target endpoint exchanged',lambda z:z['definitions'].__setitem__(tn,z['definitions'][sn]))
 bad('filter replaced by Well',lambda z:z['definitions'].__setitem__(fn,z['definitions'][wn]))
 bad('Well replaced by filter',lambda z:z['definitions'].__setitem__(wn,z['definitions'][fn]))
 bad('wrong raw Gamma position',lambda z:z['source_positions'].__setitem__('Gamma3',6716))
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
 union=I(NEG(APP(20,6,7)),APP(22,6,7))
 wrong_filter=AD(6,AD(7,IFF(APP(27,6,7),AND(APP(17,6,7),union))))
 noambient=AD(6,AD(7,IFF(APP(27,6,7),intersection)))
 reject('intersection filter changed to Gamma2 union',lambda:equal(FILTER,wrong_filter))
 reject('outside App17 factor removed',lambda:equal(FILTER,noambient))
 reject('second parameter Well replaced by first',lambda:equal(w2,w1))
 reject('second parameter domain31 replaced by domain12',lambda:equal(d31,D(12)))
 reject('target support domain23 omitted',lambda:equal(TGT,EX(23,AND(WELL(27,23),FILTER))))
 reject('second parameter prematurely renamed3',lambda:equal(FILTER,sub(FILTER,22,3)))
 reject('early output row27-to22 captures parameter22',lambda:equal(free(ED(27,TGT)),free(EARLY)))
 bad('second Well declaration omitted',lambda z:z['definitions'].pop('Gamma3ParameterBWell'))
 reject('output binder changed without bound occurrences',lambda:equal(TT3,EX(22,xa_body)))
 badW=ED(22,ED(23,AND(WELL(27,23),F22)))
 badD=EX(22,AND(D(27),target_inner))
 badF=ED(22,ED(23,AND(WELL(22,23),F3)))
 reject('output Well left at old row27',lambda:equal(TT3,badW))
 reject('output domain left at old row27',lambda:equal(TT3,badD))
 reject('output App left at old row27',lambda:equal(TT3,badF))
 reject('parameter3 changed together with output',lambda:equal(TT3,sub(TT3,3,22)))
 reject('output support23 changed prematurely',lambda:equal(TT3,ED(22,ED(28,AND(WELL(22,28),F22)))))
 budget()
 provenance={k:c[k]for k in('parent_q219_library_sha256','pure_adapter_sha256')if k in c}
 assert all(ops.get(k)==v for k,v in provenance.items())
 report.update(status='INDEPENDENT_OLD_OUTPUT_GAMMA3_OUTPUT_ROW_NATIVE_PASS',certificate_sha256=PINS[INDEX][1],exact_export=EXPORT,source_contracts_sha256=inputs['contracts']['sha256'],source_reconstruction_sha256=sha(src),source_inputs=g['inputs'],inputs=inputs,exact_arrow='ExistsD27(ExistsD23(Well27,23 AND full filter for parameter20/3)) -> ExistsD22(ExistsD23(Well22,23 AND same filter with output27 changed22))',free_labels=[1,3,17,20],all_declared_source_plan_definitions_exact=True,raw_source_relation_parameters=[[20,12],[22,31]],source_output_witnesses=[27,23],target_output_witnesses=[22,23],target_row22_absent_from_source_body=True,output27_bound_occurrences_all_renamed=True,parameter3_literal_retained=True,output_support23_retained=True,later_output_row_change_requires_parameter22_renamed_first=True,native_checker_sha256=sha(checker),native_row_semantics_sha256=sha(nr),native={'templates':len(done),'stored_rows':sum(len(v['proof'])for v in done.values()),'root_rows':len(root['proof']),'root_rows_reachable':sum(n==EXPORT for n,j in seen),'reachable_rows':len(seen),'reachable_templates':len({n for n,j in seen}),'reachable_rules':dict(rules),'root_literal_guards':len(rootne),'root_guard_instantiations':len(guarduses),'all_root_guards_consumed':True,'native97_replayed_separately':True},source_negative_controls=sc['negative'],proof_negative_controls=negatives,inherited_provenance_fields=provenance,metadata_note='Any inherited q219/adapter provenance fields match the actual native97 parent; they are not extra theorem premises.',timing={'source_seconds':source_seconds,'native_positive_seconds':native_seconds,'aggregate_seconds':time.monotonic()-START},independence_disclosure='Reviewer authored the independent source contract reader and did not author either candidate native certificate or its native97 parent.',scope='Only standalone Gamma3 output-row27-to22 arrow. All six source contracts were reconstructed as syntax against raw C1/C2 ancestry. Source parameter3 is retained and makes22 fresh for this output binder; output support23 remains literal. Full App17 AND (App20 AND App3), domains and Well preserved with exact output occurrence substitution. No earlier-stage theorem is assumed or consumed. Native97 and all candidate rows/guards replayed; no producer imports, full Gamma3, P0/PT/U, theory, machine or kernel claim; root acceptance is separate.')
try:run()
except Exception as e:report.update(status='BOUNDED_NATIVE_REVIEW_FAILED_NOT_ACCEPTED',error=repr(e),traceback=traceback.format_exc(limit=8),elapsed_seconds=time.monotonic()-START)
raw=(json.dumps(report,indent=2)+'\n').encode();assert len(raw)<3*1048576
with OUT.open('xb')as f:f.write(raw)
print(json.dumps({k:v for k,v in report.items()if k not in('inputs','source_inputs','source_negative_controls')},indent=2))
