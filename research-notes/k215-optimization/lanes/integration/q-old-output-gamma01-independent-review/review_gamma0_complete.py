"""Independent complete old-output Gamma0 source/native/linked closure review."""
from pathlib import Path
from functools import lru_cache
from collections import Counter
from datetime import datetime,timezone
import ast,copy,hashlib,json,time,traceback
START=time.monotonic();HERE=Path(__file__).resolve().parent;W=HERE.parents[2];OUT=HERE/'gamma0-complete-review.json';assert not OUT.exists()
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();report={'utc':datetime.now(timezone.utc).isoformat(),'reviewer_sha256':sha(Path(__file__))}
OPS='65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c';ROOTPIN='34fcd537b9818da191125b9cdc044f8ec8f4f5bf6810fa025d094966a53f0f09'
def budget():assert time.monotonic()-START<24.5
def run():
 # The inspected independent stage4 prefix reconstructs all previous lexical
 # bodies from raw C1/C2, then actually replays stage4 and native97. Stop before
 # its control mutations or artifact writes. Producer helpers are never loaded.
 src=HERE/'review_gamma0_stage4.py';assert sha(src)=='49cee069674c8dcf8385485352e355439527f0d32e77ac130d64cc924918e66d'
 fn=next(z for z in ast.parse(src.read_text()).body if isinstance(z,ast.FunctionDef)and z.name=='run');body=[]
 for st in fn.body:
  if isinstance(st,ast.Assign)and any(isinstance(t,ast.Name)and t.id=='negatives'for t in st.targets):break
  body.append(st)
 fn.name='source_and_stage4';fn.body=body+[ast.Return(value=ast.Call(func=ast.Name(id='locals',ctx=ast.Load()),args=[],keywords=[]))]
 ps=[('lanes/integration/q-old-output-gamma0/native-old-output-gamma0-parameter-row20-to12-certificate.json','4c831ea5138e0c446c4bfae9835584eeb68159ba5d0e7b3d798f38556e71c604')]
 env={'W':W,'HERE':HERE,'sha':sha,'ast':ast,'json':json,'copy':copy,'INDEX':0,'PINS':ps,'OPS':OPS,'time':time,'START':START,'lru_cache':lru_cache,'Counter':Counter,'budget':budget,'hashlib':hashlib}
 exec(compile(ast.fix_missing_locations(ast.Module(body=[fn],type_ignores=[])),str(src),'exec'),env);v=env['source_and_stage4']()
 g=v['g'];at=v['at'];ts=g['t'];mk=g['mk'];N=g['N'];I=g['I'];Q=g['Q'];ED=g['ED'];AD=g['AD'];D=g['D'];free=g['fv'];pair=g['im'];WELL=g['WELL'];expected=v['expected'];SRC=expected['Gamma0FullSourceClause'];TGT=expected['Gamma0FullSpecializedTargetClause'];REQ=I(SRC,TGT)
 S1,T1=v['S1SRC'],v['S1TGT'];O0=ED(27,S1);O1=ED(27,T1);O2=v['O2'];S3,T3=v['S3SRC'],v['S3TGT'];P2=AD(20,AD(12,I(WELL(20,12),O2)));P3=AD(20,T3)
 assert SRC==g['ar'](6617)==AD(20,AD(12,I(WELL(20,12),O0)))and TGT==g['cr'](297)==v['TGT']
 assert P3==v['SRC']and free(SRC)==free(TGT)==free(P2)==free(P3)=={1,17}
 assert S3==AD(12,I(WELL(20,12),O2))and T3==AD(21,I(WELL(20,21),O2))
 defs={'OriginalGamma0_6617':SRC,'SpecializedGamma0_297':TGT,'OriginalOutputO0':O0,'SupportAlignedOutputO1':O1,'RowAlignedOutputO2':O2,'OutputAlignedGamma0':P2,'ParameterSupportAlignedGamma0':P3,'ParameterSupportStage3Source':S3,'ParameterSupportStage3Target':T3,'RetainedParameterWell20_12':WELL(20,12),'OriginalFullPositiveFilter':expected['Gamma0FilterFixed']}
 paths={
 'complete':'lanes/integration/q-old-output-gamma0/native-old-output-gamma0-complete-linked-certificate.json',
 'support_lift':'lanes/integration/q-old-output-gamma0/native-old-output-gamma0-exd27-lift-linked-certificate.json',
 'stage1':'lanes/integration/q-old-output-gamma0/native-old-output-gamma0-support28-to23-certificate.json',
 'output_row':'lanes/integration/q-old-output-gamma0/native-old-output-gamma0-row27-to22-certificate.json',
 'parameter_support':'lanes/integration/q-old-output-gamma0/native-old-output-gamma0-parameter-support12-to21-certificate.json',
 'parameter_row':ps[0][0],'ops':v['opspath']}
 pins={'complete':ROOTPIN,'support_lift':'bcb714508dacf7f3fef616c6c050b26efe0001111be41b6e2fabb817a1a291b3','stage1':'77a0897c41f865f296822738b47eea7c069c1c460abe6b1b1459dfc99f62ff07','output_row':'0e154faa7ee275fa60b45fda0e505b43e5f69729a454e026ec5c7ed1041a2642','parameter_support':'1f7bc47fcf9432b249205d4b6e40c181f57a5cb473d187c3c0b5ddc22d133fb5','parameter_row':ps[0][1],'ops':OPS}
 docs={};inputs={}
 for key,path in paths.items():
  budget();raw=(W/path).read_bytes();assert len(raw)<3*1048576 and hashlib.sha256(raw).hexdigest()==pins[key];d=json.loads(raw);assert len(d['terms'])<50000;docs[key]=d;inputs[key]={'path':path,'sha256':pins[key],'bytes':len(raw),'terms':len(d['terms'])}
 exports={'complete':'oldOutputGamma0C1ToSpecializedC2','support_lift':'oldOutputGamma0SupportLiftUnderExists27','stage1':'oldOutputGamma0InnerSupport28To23','output_row':'oldOutputGamma0OutputRow27To22','parameter_support':'oldOutputGamma0ParameterSupport12To21','parameter_row':'oldOutputGamma0ParameterRow20To12'}
 arrows={'complete':REQ,'support_lift':I(O0,O1),'stage1':I(S1,T1),'output_row':I(O1,O2),'parameter_support':I(S3,T3),'parameter_row':I(P3,TGT)}
 pr=v['sc']['pr'];assert pr(v['sc']['pd']['roots']['Gamma0RequiredArrow'])==REQ
 parents={'complete':['support_lift','output_row','parameter_support','parameter_row','ops'],'support_lift':['stage1','ops']}
 def linked_source(key,z):
  get=at(z);assert z['export']==exports[key]and z['parent_files']=={p:paths[p]for p in parents[key]}and z['parent_pins']=={p:pins[p]for p in parents[key]}
  count=38 if key=='complete'else 16;assert len(z['proof'])==count and z['endpoint']==count-1 and get(z['output'])==arrows[key]
  if key=='complete':
   assert z['format']=='complete-old-output-gamma0-linked-v1'and {k:get(j)for k,j in z['definitions'].items()}==defs
   assert z['source_positions']=={'original_U':18676,'original_PT':7457,'original_P0':7385,'original_Gamma0':6617,'specialized_U':4047,'specialized_PT':1111,'specialized_P0':1065,'specialized_Gamma0':297}
   assert z['source_pins']=={'C1':'4ff4d4064fb41f21e6b4ca360881751c964aeec0e96ad37a9a7103c3f57c3c86','C2':'ca1fa0f1cd297eeab4814eeeb9a2a0543fc9a48359e423737a4147c50411cbad','specialization':'aad3dff012c6e2880ed106a918fa395ba8803a1b587e8118b1d8851fae1213e6','contract':'ef8724c6fc44f3f65226d91bc30fd1826aafddf725767b444b89a9e6c2067784','plan':'31f0e9daef2cb95590c6ba9259dd550bb272b8bd023bf28428ee2e7a46145168'}
  else:
   assert z['format']=='native-old-output-gamma0-exd27-lift-linked-v1'
   assert z['source_positions']=={'original_U':18676,'output_PT':7457,'P0':7385,'Gamma0':6617}
   assert z['source_pins']=={'C1':'4ff4d4064fb41f21e6b4ca360881751c964aeec0e96ad37a9a7103c3f57c3c86','contract':'ef8724c6fc44f3f65226d91bc30fd1826aafddf725767b444b89a9e6c2067784','plan':'31f0e9daef2cb95590c6ba9259dd550bb272b8bd023bf28428ee2e7a46145168'}
   assert {k:get(j)for k,j in z['definitions'].items()}=={'Stage1Source':S1,'Stage1Target':T1,'RetainedDomain27':D(27),'OriginalOutputExists27':O0,'LiftedOutputExists27':O1,'FullPositiveFilter':expected['Gamma0FilterFixed'],'OriginalGamma0_6617':SRC,'OriginalParameterWell20_12':WELL(20,12)}
 for key in parents:linked_source(key,docs[key])
 # All native parents are genuinely replayed; the native97 prefix is literal.
 native={'ops':v['parent'],'parameter_row':v['done']};native_metrics={};replay=v['replay'];rootcounts={'stage1':1432,'output_row':1581,'parameter_support':1562,'parameter_row':1731}
 for key,count in rootcounts.items():
  d=docs[key];get=at(d);assert d['parent_certificate_sha256']==OPS and len(d['templates'])==98 and d['templates'][:97]==docs['ops']['templates']and d['terms'][:len(docs['ops']['terms'])]==docs['ops']['terms']
  assert d['roots']==[exports[key]];r=d['templates'][-1];assert r['name']==exports[key]and r['parameters']==r['guards']==[]and len(r['proof'])==count
  assert get(r['output'])==arrows[key]and get(r['proof'][r['endpoint']]['formula'])==arrows[key]
  if key not in native:native[key],_,_,pc=replay(d);assert not pc.get('CODE_ALIAS_R00',0)
  ct=d['terms'];pool={tuple(t):j for j,t in enumerate(ct)};ne={frozenset(x)for x in r['disequalities']};uses=[]
  assert len(ne)==(25 if key in('stage1','output_row')else 27)
  for a,b in ne:assert ct[a][0]==ct[b][0]=='NUM'and ct[a][1]!=ct[b][1]
  for j,row in enumerate(r['proof']):
   if row['rule']!='CALL':continue
   name,args,orders=row['args'];callee=native[key][name];mapping=dict(zip(callee['parameters'],args))
   @lru_cache(None)
   def inst(i):
    if i in mapping:return mapping[i]
    t=ct[i];return pool[(t[0],inst(t[1]),inst(t[2]))]if t[0]in('I','Q','R','E')else i
   for a,b in callee['disequalities']:
    a,b=inst(a),inst(b);assert frozenset((a,b))in ne and ct[a][0]==ct[b][0]=='NUM'and ct[a][1]!=ct[b][1];uses.append([j,a,b])
  assert {frozenset((a,b))for _,a,b in uses}==ne
  native_metrics[key]={'templates':98,'root_rows':count,'literal_guards':len(ne),'root_guard_instantiations':len(uses)}
 # Closed recursive CALL/MP/GEN checking, with every parent selector pinned.
 caches={};edgecache={};active=set();linkedguards=[]
 def check_linked(key,z=None):
  if z is None and key in caches:return caches[key]
  original=z is None;z=docs[key]if original else z;linked_source(key,z);assert key not in active;active.add(key)
  get=at(z);vals=[];edges=[]
  try:
   for j,row in enumerate(z['proof']):
    rule=row['rule'];args=row['args']
    if rule=='CALL':
     p=row['parent'];name=row['export'];assert p in parents[key]
     if p in parents:
      assert args==[]and name==exports[p];result=check_linked(p);edge=[('linked',p,docs[p]['endpoint'])]
     else:
      assert p in native and name in native[p]
      if p!='ops':assert name==exports[p]and args==[]
      schema=native[p][name];assert len(args)==len(schema['parameters'])and schema['guards']==[];mapping=dict(zip(schema['parameters'],[get(x)for x in args]));doc=docs[p]
      @lru_cache(None)
      def inst(i):
       if i in mapping:return mapping[i]
       t=doc['terms'][i]
       if t[0]=='NUM':return N(t[1])
       assert t[0]in('I','Q','R','E');return mk(t[0],inst(t[1]),inst(t[2]))
      for a,b in schema['disequalities']:
       a,b=ts[inst(a)],ts[inst(b)];assert a[0]==b[0]=='NUM'and a[1]!=b[1];linkedguards.append([key,j,a[1],b[1]])
      result=inst(schema['output']);edge=[('native',p,name,schema['endpoint'])]
    elif rule=='MP':
     assert len(args)==2 and all(type(x)is int and 0<=x<j for x in args);a,b=pair(vals[args[0]]);assert a==vals[args[1]];result=b;edge=[('linked',key,x)for x in args]
    elif rule=='GEN':
     assert len(args)==2 and type(args[1])is int and 0<=args[1]<j;label=ts[get(args[0])];assert label[0]=='NUM';result=Q(label[1],vals[args[1]]);edge=[('linked',key,args[1])]
    else:raise AssertionError('unsupported linked rule '+rule)
    assert result==get(row['formula']);vals.append(result);edges.append(edge)
   result=vals[z['endpoint']];assert result==get(z['output'])==arrows[key]
   if original:caches[key]=result;edgecache[key]=edges
   return result
  finally:active.remove(key)
 assert check_linked('complete')==REQ;positiveguards=list(linkedguards)
 todo=[('linked','complete',37)];seen=set();rules=Counter()
 while todo:
  k=todo.pop()
  if k in seen:continue
  seen.add(k)
  if k[0]=='linked':todo.extend(edgecache[k[1]][k[2]]);continue
  _,p,n,j=k;row=native[p][n]['proof'][j];rule=row['rule'];args=row['args'];rules[rule]+=1
  if rule=='CALL':todo.append(('native',p,args[0],native[p][args[0]]['endpoint']))
  elif rule=='MP':todo.extend(('native',p,n,x)for x in args)
  elif rule=='GEN':todo.append(('native',p,n,args[1]))
  else:assert rule in('R8','H1','H2','H3','H4','H5','H6','SYM','GATE_Q218')
 for key,count in [('complete',38),('support_lift',16)]:assert {k[2]for k in seen if k[0]=='linked'and k[1]==key}==set(range(count))
 assert {k[1]for k in seen if k[0]=='native'}==set(native)
 for key,count in rootcounts.items():
  assert {k[3]for k in seen if k[0]=='native'and k[1]==key and k[2]==exports[key]}==set(range(count));native_metrics[key]['all_root_rows_reachable']=True
 negative=[]
 def reject(label,fn):
  budget()
  try:fn()
  except(AssertionError,KeyError,IndexError,ValueError,TypeError):negative.append(label)
  else:raise AssertionError('corruption accepted '+label)
 def bad(label,edit,key='complete'):
  z=copy.deepcopy(docs[key]);edit(z);reject(label,lambda:check_linked(key,z))
 for row in(0,1,23,34):
  bad(f'unproved export at row{row}',lambda z,row=row:z['proof'][row].__setitem__('export','unproved'))
  bad(f'omitted supplier row{row}',lambda z,row=row:z['proof'].pop(row))
 bad('acceptance metadata used as premise',lambda z:z['proof'][0].__setitem__('parent','acceptance'))
 bad('wrong native parent pin',lambda z:z['parent_pins'].__setitem__('parameter_row',OPS))
 bad('arbitrary IMPORT_COMPONENT',lambda z:z['proof'][0].__setitem__('rule','IMPORT_COMPONENT'))
 bad('unpaid ALPHA rule',lambda z:z['proof'][1].__setitem__('rule','ALPHA'))
 bad('open HYP rule',lambda z:z['proof'][1].__setitem__('rule','HYP'))
 bad('future MP',lambda z:z['proof'][3]['args'].__setitem__(0,37))
 bad('wrong MP antecedent',lambda z:z['proof'][3]['args'].__setitem__(1,1))
 bad('wrong support GEN binder',lambda z:z['proof'][14]['args'].__setitem__(0,z['proof'][21]['args'][0]))
 bad('wrong outer GEN binder',lambda z:z['proof'][29]['args'].__setitem__(0,z['proof'][14]['args'][0]))
 bad('intermediate output substituted for source',lambda z:z['definitions'].__setitem__('OriginalGamma0_6617',z['definitions']['OutputAlignedGamma0']))
 bad('unconditional specialized target',lambda z:z.__setitem__('output',z['definitions']['SpecializedGamma0_297']))
 bad('child lift unproved supplier',lambda z:z['proof'][0].__setitem__('export','unproved'),'support_lift')
 bad('child lift wrong GEN binder',lambda z:z['proof'][12]['args'].__setitem__(0,2),'support_lift')
 bad('child lift loses retained domain27',lambda z:z['definitions'].__setitem__('RetainedDomain27',z['definitions']['Stage1Source']),'support_lift')
 for key in rootcounts:
  z=copy.deepcopy(docs[key]);z['templates'][-1]['disequalities'].pop();reject(key+' consumed guard removed',lambda z=z:replay(z))
 def equal(a,b):assert a==b
 reject('positive filter replaced by Gamma1 negative filter',lambda:equal(expected['Gamma0FilterFixed'],expected['Gamma1FilterFixed']))
 reject('original parameter Well omitted',lambda:equal(SRC,AD(20,AD(12,O0))))
 reject('original parameter support domain omitted',lambda:equal(SRC,AD(20,Q(12,I(WELL(20,12),O0)))))
 budget()
 report.update(status='INDEPENDENT_COMPLETE_OLD_OUTPUT_GAMMA0_SOURCE_NATIVE_LINKED_PASS',certificate_sha256=ROOTPIN,exact_export=exports['complete'],source_prefix_reviewer_sha256=sha(src),exact_direction='raw C1 Gamma0_6617 -> literal specialized C2 Gamma0_297',free_labels=[1,17],all_definitions_exact=True,native_libraries=len(native),native_templates_by_library={k:len(lib)for k,lib in native.items()},native_root_metrics=native_metrics,new_linked_rows=38,child_linked_rows=16,all54_linked_rows_reachable=True,all_suppliers_consumed=True,all_native_root_rows_reachable=True,reachable_native_rows=sum(k[0]=='native'for k in seen),reachable_native_rules=dict(rules),linked_literal_guard_instantiations=len(positiveguards),negative_controls=negative,source_inputs=g['inputs'],proof_inputs=inputs,largest_proof_bytes=max(x['bytes']for x in inputs.values()),largest_proof_terms=max(x['terms']for x in inputs.values()),elapsed_seconds=time.monotonic()-START,independence_disclosure='Reviewer authored the independent source contracts/component reviewers; no candidate/native parent/linked producer code was imported or authored by this reviewer.',scope='Complete exact old-output Gamma0 clause implication only. Raw endpoint ancestry, expanded positive App filter, domains, Well guards, all actual native parents and linked consumers checked. No receipt premises, full P0/PT/U/C1, intended-theory, machine or kernel claim.')
try:run()
except Exception as e:report.update(status='BOUNDED_COMPLETE_REVIEW_FAILED_NOT_ACCEPTED',error=repr(e),traceback=traceback.format_exc(limit=8),elapsed_seconds=time.monotonic()-START)
raw=(json.dumps(report,indent=2)+'\n').encode();assert len(raw)<3*1048576
with OUT.open('xb')as f:f.write(raw)
print(json.dumps({k:v for k,v in report.items()if k not in('source_inputs','proof_inputs')},indent=2))
