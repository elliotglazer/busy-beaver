"""Independent Gamma1 ExD27 context lift with actual native parent replay."""
from pathlib import Path
from functools import lru_cache
from collections import Counter
from datetime import datetime,timezone
import ast,copy,hashlib,json,time,traceback
START=time.monotonic();HERE=Path(__file__).resolve().parent;W=HERE.parents[2];OUT=HERE/'gamma1-exd27-lift-review-v2.json';assert not OUT.exists()
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();report={'utc':datetime.now(timezone.utc).isoformat(),'reviewer_sha256':sha(Path(__file__))}
OPS='65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c';PIN='3d8003f0bf78dd329c5ebf49070148815fa8b65f42bf08569fa4091c3ee656b5'
def budget():assert time.monotonic()-START<24.5
def run():
 # Reuse the inspected independent reviewer only through full positive source,
 # native replay and exact guard/consumption validation. No producer imports.
 src=HERE/'review_gamma1.py';assert sha(src)=='4ea6b02bc3ed496cf9ca36a16e42a87dbca4ca4f2f1bcd3a2cfd9e65cbe24950'
 fn=next(z for z in ast.parse(src.read_text()).body if isinstance(z,ast.FunctionDef)and z.name=='run');body=[]
 for st in fn.body:
  if isinstance(st,ast.Assign)and any(isinstance(t,ast.Name)and t.id=='negatives'for t in st.targets):break
  body.append(st)
 fn.name='validated_parent';fn.body=body+[ast.Return(value=ast.Call(func=ast.Name(id='locals',ctx=ast.Load()),args=[],keywords=[]))]
 ps=[None,('lanes/integration/q-old-output-gamma1/native-old-output-gamma1-inner-support-certificate.json','78ee70efa022c13a424a755e7523cb5d9876d795ec285109b51cdea08057afcb')]
 env={'W':W,'HERE':HERE,'sha':sha,'ast':ast,'json':json,'copy':copy,'INDEX':1,'PINS':ps,'OPS':OPS,'time':time,'START':START,'lru_cache':lru_cache,'Counter':Counter,'budget':budget,'hashlib':hashlib}
 exec(compile(ast.fix_missing_locations(ast.Module(body=[fn],type_ignores=[])),str(src),'exec'),env);v=env['validated_parent']()
 g=v['g'];at=v['at'];ts=g['t'];mk=g['mk'];N=g['N'];I=g['I'];Q=g['Q'];AND=g['AND'];EX=g['EX'];ED=g['ED'];D=g['D'];free=g['fv'];pair=g['im'];S=v['SRC'];T=v['TGT'];SOUT=ED(27,S);TOUT=ED(27,T);REQ=I(SOUT,TOUT)
 expected=v['expected'];assert free(SOUT)==free(TOUT)=={1,17,20}and g['ar'](6644)==SOUT
 assert S==ED(28,AND(g['WELL'](27,28),expected['Gamma1FilterFixed']))and T==ED(23,AND(g['WELL'](27,23),expected['Gamma1FilterFixed']))
 def load(path,pin):
  raw=(W/path).read_bytes();assert len(raw)<3*1048576 and hashlib.sha256(raw).hexdigest()==pin;d=json.loads(raw);assert len(d.get('terms',[]))<50000;return d
 path='lanes/integration/q-old-output-gamma1/native-old-output-gamma1-exd27-lift-linked-certificate.json';c=load(path,PIN)
 plan=load('lanes/integration/q-old-output-gamma1/next-step-formulas.json','0d4498df43b7be1e0031a3d0ce1fad1053969f46137c26648e9007ca38fa1ec1');pr=at(plan)
 assert pr(plan['roots']['LiftStage1UnderExists27Required'])==REQ and pr(plan['roots']['OriginalOutputExists27'])==SOUT and pr(plan['roots']['Stage2SourceIntermediate'])==TOUT
 paths={'stage1':ps[1][0],'ops':v['opspath']};pins={'stage1':ps[1][1],'ops':OPS};docs={'stage1':v['c'],'ops':v['ops']};native={'stage1':v['done'],'ops':v['parent']}
 EXDEFS={'Stage1Source':S,'Stage1Target':T,'RetainedDomain27':D(27),'OriginalOutputExists27':SOUT,'LiftedOutputExists27':TOUT,'FullNegativeFilter':expected['Gamma1FilterFixed'],'OriginalGamma1_6649':expected['Gamma1FullSourceClause'],'OriginalParameterWell20_12':expected['Gamma1ParameterWellRetained']}
 def source_check(z):
  get=at(z);assert z['format']=='native-old-output-gamma1-exd27-lift-linked-v1'and z['export']=='oldOutputGamma1SupportLiftUnderExists27'
  assert z['parent_files']==paths and z['parent_pins']==pins
  assert z['source_pins']=={'C1':'4ff4d4064fb41f21e6b4ca360881751c964aeec0e96ad37a9a7103c3f57c3c86','contract':'ef8724c6fc44f3f65226d91bc30fd1826aafddf725767b444b89a9e6c2067784','plan':'0d4498df43b7be1e0031a3d0ce1fad1053969f46137c26648e9007ca38fa1ec1'}
  assert z['source_positions']=={'original_U':18676,'output_PT':7457,'P0':7385,'Gamma1':6649,'original_output_exists27':6644,'original_inner_exists28':6638}
  assert {k:get(j)for k,j in z['definitions'].items()}==EXDEFS
  assert len(z['proof'])==16 and z['endpoint']==15 and get(z['output'])==REQ
 source_check(c)
 def check_rows(z):
  assert z['parent_files']==paths and z['parent_pins']==pins;get=at(z);vals=[];edges=[];usedguards=[]
  for j,row in enumerate(z['proof']):
   rule=row['rule'];args=row['args']
   if rule=='CALL':
    parent=row['parent'];name=row['export'];assert parent in native and name in native[parent]
    if parent=='stage1':assert name=='oldOutputGamma1InnerSupport28To23'and args==[]
    schema=native[parent][name];assert len(args)==len(schema['parameters'])and schema['guards']==[]
    mapping=dict(zip(schema['parameters'],[get(k)for k in args]));doc=docs[parent]
    @lru_cache(None)
    def inst(i):
     if i in mapping:return mapping[i]
     t=doc['terms'][i]
     if t[0]=='NUM':return N(t[1])
     assert t[0]in('I','Q','R','E');return mk(t[0],inst(t[1]),inst(t[2]))
    for a,b in schema['disequalities']:
     a,b=ts[inst(a)],ts[inst(b)];assert a[0]==b[0]=='NUM'and a[1]!=b[1];usedguards.append([j,a[1],b[1]])
    result=inst(schema['output']);edge=[('native',parent,name,schema['endpoint'])]
   elif rule=='MP':
    assert len(args)==2 and all(type(x)is int and 0<=x<j for x in args);a,b=pair(vals[args[0]]);assert a==vals[args[1]];result=b;edge=[('linked',x)for x in args]
   elif rule=='GEN':
    assert len(args)==2 and type(args[1])is int and 0<=args[1]<j;label=ts[get(args[0])];assert label[0]=='NUM';result=Q(label[1],vals[args[1]]);edge=[('linked',args[1])]
   else:raise AssertionError('unsupported linked rule '+rule)
   assert result==get(row['formula']);vals.append(result);edges.append(edge)
  assert z['endpoint']==15 and vals[15]==get(z['output']);return edges,usedguards
 edges,usedguards=check_rows(c);todo=[('linked',15)];seen=set();rules=Counter()
 while todo:
  k=todo.pop()
  if k in seen:continue
  seen.add(k)
  if k[0]=='linked':todo.extend(edges[k[1]]);continue
  _,p,n,j=k;row=native[p][n]['proof'][j];rule=row['rule'];args=row['args'];rules[rule]+=1
  if rule=='CALL':todo.append(('native',p,args[0],native[p][args[0]]['endpoint']))
  elif rule=='MP':todo.extend(('native',p,n,x)for x in args)
  elif rule=='GEN':todo.append(('native',p,n,args[1]))
  else:assert rule in('R8','H1','H2','H3','H4','H5','H6','SYM','GATE_Q218')
 assert {k[1]for k in seen if k[0]=='linked'}==set(range(16))
 assert {k[1]for k in seen if k[0]=='native'}=={'stage1','ops'}
 assert {k[3]for k in seen if k[0]=='native'and k[1]=='stage1'and k[2]=='oldOutputGamma1InnerSupport28To23'}==set(range(1440))
 negative=[]
 def reject(label,fn):
  budget()
  try:fn()
  except(AssertionError,KeyError,IndexError,ValueError,TypeError):negative.append(label)
  else:raise AssertionError('corruption accepted '+label)
 def bad(label,edit,check=check_rows):
  z=copy.deepcopy(c);edit(z);reject(label,lambda:check(z))
 bad('unproved stage1 export',lambda z:z['proof'][0].__setitem__('export','unproved'))
 bad('stage1 replaced by ops library',lambda z:z['proof'][0].__setitem__('parent','ops'))
 bad('wrong stage1 hash',lambda z:z['parent_pins'].__setitem__('stage1',OPS))
 bad('review metadata used as theorem',lambda z:z['proof'][0].__setitem__('parent','acceptance'))
 bad('stage1 CALL acquires an argument',lambda z:z['proof'][0]['args'].append(z['definitions']['Stage1Source']))
 bad('unpaid IMPORT_COMPONENT',lambda z:z['proof'][0].__setitem__('rule','IMPORT_COMPONENT'))
 bad('unpaid ALPHA',lambda z:z['proof'][0].__setitem__('rule','ALPHA'))
 bad('open HYP',lambda z:z['proof'][0].__setitem__('rule','HYP'))
 bad('future MP',lambda z:z['proof'][2]['args'].__setitem__(0,15))
 bad('wrong MP antecedent',lambda z:z['proof'][2]['args'].__setitem__(1,1))
 bad('wrong GEN binder',lambda z:z['proof'][12]['args'].__setitem__(0,2))
 bad('wrong GEN source row',lambda z:z['proof'][12]['args'].__setitem__(1,8))
 bad('unpaid raw substitution',lambda z:z['proof'][12].__setitem__('rule','SUBST'))
 bad('missing consumed row',lambda z:z['proof'].pop(0))
 bad('domain27 replaced by stage1 source',lambda z:z['definitions'].__setitem__('RetainedDomain27',z['definitions']['Stage1Source']),source_check)
 bad('unconditional lifted target',lambda z:z.__setitem__('output',z['definitions']['LiftedOutputExists27']),source_check)
 bad('lift source and target exchanged',lambda z:z['definitions'].__setitem__('OriginalOutputExists27',z['definitions']['LiftedOutputExists27']),source_check)
 def equal(a,b):assert a==b
 reject('Exists27 lift loses D27',lambda:equal(TOUT,EX(27,T)))
 reject('Exists27 lift uses support23 as outer binder',lambda:equal(TOUT,ED(23,T)))
 reject('Gamma1 filter becomes Gamma0',lambda:equal(expected['Gamma1FilterFixed'],expected['Gamma0FilterFixed']))
 for label,edit in [('actual stage1 guard deleted',lambda z:z['templates'][-1]['disequalities'].pop()),('actual stage1 native rule forged',lambda z:z['templates'][-1]['proof'][0].__setitem__('rule','ALPHA')),('actual stage1 endpoint forged',lambda z:z['templates'][-1].__setitem__('output',z['definitions']['TargetInnerExists23']))]:
  z=copy.deepcopy(v['c']);edit(z);reject(label,lambda z=z:v['replay'](z))
 budget()
 report.update(status='INDEPENDENT_GAMMA1_EXD27_LIFT_SOURCE_NATIVE_LINKED_PASS',prior_attempt={'reviewer_sha256':sha(HERE/'review_gamma1_exd27_lift.py'),'receipt_sha256':sha(HERE/'gamma1-exd27-lift-review.json'),'result':'Reviewer wrapper omitted hashlib in extracted-function globals; stopped before native replay.'},certificate_sha256=PIN,exact_export=c['export'],source_parent_reviewer_sha256=sha(src),source_contracts_sha256='ef8724c6fc44f3f65226d91bc30fd1826aafddf725767b444b89a9e6c2067784',source_inputs=g['inputs'],actual_parent_inputs=v['inputs'],free_labels=[1,17,20],new_linked_rows=16,new_linked_rows_reachable=16,stage1_rows_reachable=1440,actual_native_templates_replayed={'stage1':len(v['done']),'ops':len(v['parent'])},all_native_rows_replayed=sum(len(x['proof'])for lib in native.values()for x in lib.values()),reachable_native_rows=sum(k[0]=='native'for k in seen),reachable_rules=dict(rules),stage1_literal_guards=25,stage1_guard_instantiations=len(v['guarduses']),linked_call_literal_guards=len(usedguards),all_parents_consumed=True,negative_controls=negative,elapsed_seconds=time.monotonic()-START,scope='Exact ExD27 context lift of actual Gamma1 support-stage1 only. Both native parent libraries and all reachable consumer rows replayed; full D27, D28/D23, Well and App17 AND NOT App20 retained. No producer imports, acceptance metadata premise, stage2 consumption, parameter-context lift, full Gamma1/P0/PT/U or kernel claim.')
try:run()
except Exception as e:report.update(status='BOUNDED_LINKED_REVIEW_FAILED_NOT_ACCEPTED',error=repr(e),traceback=traceback.format_exc(limit=8),elapsed_seconds=time.monotonic()-START)
raw=(json.dumps(report,indent=2)+'\n').encode();assert len(raw)<3*1048576
with OUT.open('xb')as f:f.write(raw)
print(json.dumps({k:v for k,v in report.items()if k not in('source_inputs','actual_parent_inputs')},indent=2))
