"""Independent final specialized-U modular join; previously replayed closed proofs stay opaque lemmas."""
from pathlib import Path
from functools import lru_cache
from collections import Counter
from datetime import datetime,timezone
import ast,copy,hashlib,json,time,traceback
START=time.monotonic();HERE=Path(__file__).resolve().parent;W=HERE.parents[2];OUT=HERE/'review-v2.json';assert not OUT.exists()
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();report={'utc':datetime.now(timezone.utc).isoformat(),'reviewer_sha256':sha(Path(__file__))}
OPS='65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c'
STAGEPINS={'alpha':'22d6f03a52a74a8312dbdb6ebf221eed7bc968c60e6535c4e0c15a1409cf4a48','u_bridge':'b7813af0a02b0f6a56e794707084fc3fdb0d19fce622e1969c08fd4b9f8b3617'}
ROOTPIN='129b04e1c6ed6295ae8a6365b9ee5f02144a57f6824f3595b5afb4bf6dcf20b9'
def budget():assert time.monotonic()-START<24

def run():
 usource=W/'lanes/integration/q-whole-u-stages-source-review/review-v2.py';assert sha(usource)=='a185f12be64694499bb3a412bab6bee3f31f92cd1d9ef790b6c5fe0647d84a39'
 fn=next(z for z in ast.parse(usource.read_text()).body if isinstance(z,ast.FunctionDef)and z.name=='run');body=[]
 for st in fn.body:
  if isinstance(st,ast.Assign)and any(isinstance(t,ast.Name)and t.id=='defs'for t in st.targets):break
  body.append(st)
 fn.name='source_only';fn.body=body+[ast.Return(value=ast.Call(func=ast.Name(id='locals',ctx=ast.Load()),args=[],keywords=[]))]
 env={'W':W,'sha':sha,'budget':budget,'ast':ast,'json':json,'hashlib':hashlib,'lru_cache':lru_cache};exec(compile(ast.fix_missing_locations(ast.Module(body=[fn],type_ignores=[])),str(usource),'exec'),env)
 u=env['source_only']();s=u['s'];ts=s['ts'];mk=s['mk'];num=s['num'];I=s['I'];reader=s['reader'];free=s['free'];IU,HU,CU=(u[k]for k in('IU','HU','CU'))
 ORIGINAL=u['original'];RAW=s['cx'](13199);rawdoc=u['docs']['raw']
 assert rawdoc['roots']['X0Constant_X17']==13472 and rawdoc['roots']['X0Composition_X17']==9457
 c2path=s['g']['find_path'](rawdoc,13472,13199);c2node,c2pol,c2bind=u['trace'](s['cx'](13472),c2path)
 assert c2node==RAW and c2pol==1 and 22 in c2bind and free(RAW)=={1,22}
 assert u['capture_sub'](RAW,22,27)==ORIGINAL and [27,4097,22,27]in u['captures']
 assert free(ORIGINAL)==free(IU)==free(HU)==free(CU)=={1,27}
 assert ORIGINAL!=RAW and ORIGINAL!=IU and IU!=CU
 positive_capture_events=copy.deepcopy(u['captures'])
 inputs={};docs={}
 def load(key,path,pin):
  raw=path.read_bytes();assert len(raw)<3*1048576 and hashlib.sha256(raw).hexdigest()==pin;c=json.loads(raw);assert len(c.get('terms',[]))<50000
  inputs[key]={'path':str(path.relative_to(W)).replace('\\','/'),'sha256':pin,'bytes':len(raw),'terms':len(c.get('terms',[]))};docs[key]=c;return c
 root=load('composition',W/'lanes/integration/q-specialized-u-to-canonical/native-specialized-u-to-canonical-linked-certificate.json',ROOTPIN)
 paths={'alpha':'lanes/integration/q-u-alpha-chain-complete/native-u-alpha-chain-complete-linked-certificate.json','u_bridge':'lanes/integration/q-whole-u-complete/native-whole-u-complete-linked-certificate.json','ops':'lanes/k-schema/viable-alternative/native-neighborhood-probe-change-certificate.json'}
 pins={**STAGEPINS,'ops':OPS}
 for key,path in paths.items():load(key,W/path,pins[key])
 exports={'alpha':'specializedCanonicalUToAlignedIntermediate','u_bridge':'alignedIntermediateUToCanonicalU9325'}
 stageforms={'alpha':I(ORIGINAL,IU),'u_bridge':I(IU,CU)}
 acceptancepins={'alpha':'621f4903c06c18dc4e7920e278bd29d4477911f2990b857d699db2990a85c5cb','u_bridge':'0cc4bbf0318c537f5691e38a63ecf97d1a66bb7c452180735418c91ef6c071b4'}
 acceptancepaths={'alpha':'review/q-u-alpha-chain-accepted-20261119.json','u_bridge':'review/q-whole-u-complete-accepted-20261119.json'}
 evidence={}
 def verify_binding(key,a,rr,ir):
  cert=docs[key];rows=13 if key=='alpha'else 5
  expected={'path':paths[key],'sha256':pins[key],'export':exports[key],'rows':rows}
  if key=='alpha':expected['terms']=len(cert['terms'])
  assert a['certificate']==expected
  assert a['status']==('ACCEPTED_EXACT_CANONICAL_U_ALPHA_CHAIN_NATIVE_LINKED_PROOF'if key=='alpha'else'ACCEPTED_EXACT_ALIGNED_INTERMEDIATE_U_TO_CANONICAL_U_MODULAR_FINITE_PROOF')
  assert a['free_labels']==[1,27]and a['kernel_proof']is False
  for r in(rr,ir):
   assert r['certificate_sha256']==pins[key]and r['reviewer_sha256']==a['independent_reviewer']['sha256']and r['free_labels']==[1,27]
   if key=='alpha':
    assert r['status']=='INDEPENDENT_ALPHA_CHAIN_SOURCE_NATIVE_LINKED_PASS'and r['source_reconstructed_without_producer_import']is True
    assert r['linked_metrics']['candidate']['rows']==r['linked_metrics']['candidate']['reachable_rows']==rows
    assert r['all_linked_rows_reachable']is True and r['native_libraries']==13 and r['all_linked_rows']==143
    assert r['initial']=='S(raw canonical C2 U13199,22,27)'and r['final']=='aligned intermediate OutputWholeU of ed38b035...'
   else:
    assert r['status']=='INDEPENDENT_MODULAR_WHOLE_U_COMPOSITION_PASS'and r['exact_export']==exports[key]
    assert r['composition_rows']==r['reachable_composition_rows']==rows and r['native_library_replayed']==OPS
    assert r['native_templates_replayed']==97 and r['reachable_native_rows']==155
    assert r['acceptance_records_used_as_inference_premises']is False
    assert a['stage_evidence']==r['stage_evidence']
  get=reader(cert);assert cert['export']==exports[key]and get(cert['output'])==stageforms[key]and get(cert['proof'][cert['endpoint']]['formula'])==stageforms[key]and len(cert['proof'])==rows
  ds=cert['definitions']
  if key=='alpha':
   assert get(ds['U0'])==ORIGINAL and get(ds['U4'])==IU and get(ds['OriginalCanonicalC2U13199'])==RAW and get(ds['CanonicalC1U9325'])==CU
  else:
   assert get(ds['IntermediateU'])==IU and get(ds['CanonicalU9325'])==CU and get(ds['HybridCanonicalInputsIntermediateOutputs'])==HU
 for key in STAGEPINS:
  a=load(key+'_acceptance',W/acceptancepaths[key],acceptancepins[key])
  rr=load(key+'_root_replay',W/a['root_review']['path'],a['root_review']['sha256']);ir=load(key+'_independent_receipt',W/a['independent_receipt']['path'],a['independent_receipt']['sha256'])
  for k in('root_runner','independent_reviewer'):
   pp=(W/a[k]['path']).resolve();assert pp.is_relative_to(W.resolve())and pp.stat().st_size<3*1048576 and sha(pp)==a[k]['sha256']
  verify_binding(key,a,rr,ir)
  evidence[key]={'acceptance':inputs[key+'_acceptance'],'root_replay':inputs[key+'_root_replay'],'independent_receipt':inputs[key+'_independent_receipt'],'closed_export':exports[key],'closure_replayed_now':False}
 # Preserve and check the actual whole-U transitive review evidence, without rerunning its closures.
 for key,ev in docs['u_bridge_acceptance']['stage_evidence'].items():
  for kind in('acceptance','root_replay','independent_receipt'):
   q=ev[kind];d=load(key+'_'+kind,W/q['path'],q['sha256']);assert inputs[key+'_'+kind]==q
  a=docs[key+'_acceptance']
  assert a['certificate']['sha256']in ('da484db855b0eef9a0edc9161f1cbbf771da28b484878e8861e2a882c4416b32','be0b1d72a59a54367e0b5508b49749934303b88e927af612728a3b0082c60618')
  assert a['certificate']['export']==ev['closed_export']and a['kernel_proof']is False
 def source_check(c):
  get=reader(c);assert c['format']=='exact-specialized-u-to-canonical-modular-linked-v1'and c['export']=='specializedCanonicalC2UToCanonicalC1U'
  assert c['parent_pins']==pins and c['parent_files']==paths
  assert {k:get(j)for k,j in c['definitions'].items()}=={'SpecializedCanonicalC2U':ORIGINAL,'AlignedIntermediateU':IU,'RawCanonicalC2U13199':RAW,'CanonicalU9325':CU}
  assert c['source_pins']=={'canonical':'07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f','intermediate':'ed38b035e0b1079a1daa78d89f586a7e42985d2323c6840a77fe03febb10a4c7','intake':'073b833410a8c00011cf241d7728bb6e12717a158f726bd86a2df10032349c5a','independent_source':'e25b94110cbf741de75b44572be947b130b3df11e18e1b31d8e48e0cab708538'}
  assert len(c['proof'])==5 and c['endpoint']==4 and get(c['output'])==I(ORIGINAL,CU)
  assert c['modular_validation_requirements']=={'stage_closures_replayed_here':False,'requires_independent_root_acceptance_of_stage_hashes':list(STAGEPINS.values()),'acceptance_records_are_not_inference_premises':True}
 source_check(root)
 checker=W/'lanes/logical-basis/bb195-metatheory/check-native-library-q218.py';assert sha(checker)=='b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750'
 nr=W/'lanes/equality-seed/full-q-n-calculus/review_native_implication_transport.py';assert sha(nr)=='e5c1ef4a68cd35245203af5062dd8320c0f258728b2aeda5e680889bd71e934e'
 setup=[]
 for st in ast.parse(checker.read_text()).body:
  if isinstance(st,ast.Assign)and isinstance(st.targets[0],ast.Tuple):break
  setup.append(st)
 ne={'__file__':str(checker)};exec(compile(ast.Module(body=setup,type_ignores=[]),str(checker),'exec'),ne);replay=ne['ns']['replay']
 native,_,_,primitive_counts=replay(docs['ops']);assert not primitive_counts.get('CODE_ALIAS_R00',0)
 def check_rows(c):
  assert c['parent_pins']==pins and c['parent_files']==paths;get=reader(c);values=[];edges=[]
  for j,r in enumerate(c['proof']):
   args=r['args'];kind=r['rule']
   if kind=='CALL':
    key=r['parent'];ex=r['export'];assert key in paths
    if key in STAGEPINS:
     assert args==[]and ex==exports[key];result=stageforms[key];edge=[('stage',key)]
    else:
     assert key=='ops'and ex=='composition'and ex in native;schema=native[ex];assert len(args)==len(schema['parameters'])and not schema['guards']
     mapping=dict(zip(schema['parameters'],[get(k)for k in args]))
     @lru_cache(None)
     def inst(k):
      if k in mapping:return mapping[k]
      t=docs['ops']['terms'][k]
      if t[0]=='NUM':return num(t[1])
      assert t[0]in('I','Q','R','E');return mk(t[0],inst(t[1]),inst(t[2]))
     for a,b in schema['disequalities']:
      a,b=ts[inst(a)],ts[inst(b)];assert a[0]==b[0]=='NUM'and a[1]!=b[1]
     result=inst(schema['output']);edge=[('native',ex,schema['endpoint'])]
   elif kind=='MP':
    assert len(args)==2 and all(type(k)is int and 0<=k<j for k in args);a,b=s['pair'](values[args[0]]);assert a==values[args[1]];result=b;edge=[('linked',k)for k in args]
   else:raise AssertionError('unsupported composition row '+kind)
   assert result==get(r['formula']);values.append(result);edges.append(edge)
  assert c['endpoint']==4 and values[4]==get(c['output']);return edges
 edges=check_rows(root);todo=[('linked',4)];seen=set();primitive=Counter()
 while todo:
  key=todo.pop()
  if key in seen:continue
  seen.add(key)
  if key[0]=='stage':continue
  if key[0]=='linked':todo.extend(edges[key[1]]);continue
  _,name,j=key;r=native[name]['proof'][j];kind=r['rule'];args=r['args']
  if kind=='CALL':todo.append(('native',args[0],native[args[0]]['endpoint']))
  elif kind=='MP':todo.extend(('native',name,k)for k in args)
  elif kind=='GEN':todo.append(('native',name,args[1]))
  else:primitive[kind]+=1
 assert sum(k[0]=='linked'for k in seen)==5 and {k[1]for k in seen if k[0]=='stage'}==set(STAGEPINS)
 assert not(set(primitive)-{'R8','H1','H2','H3','H4','H5','H6','SYM','GATE_Q218'})
 negative=[]
 def reject(label,fn):
  budget()
  try:fn()
  except(AssertionError,KeyError,IndexError,ValueError,TypeError):negative.append(label)
  else:raise AssertionError('corruption accepted '+label)
 def bad(edit,check=check_rows):q=copy.deepcopy(root);edit(q);check(q)
 reject('unproved alpha-chain export',lambda:bad(lambda q:q['proof'][0].__setitem__('export','unproved')))
 reject('accepted parents exchanged',lambda:bad(lambda q:q['proof'][0].__setitem__('parent','u_bridge')))
 reject('acceptance record used as theorem',lambda:bad(lambda q:q['proof'][0].__setitem__('parent','alpha_acceptance')))
 reject('forged stage pin',lambda:bad(lambda q:q['parent_pins'].__setitem__('alpha',pins['u_bridge'])))
 reject('unsupported IMPORT_COMPONENT',lambda:bad(lambda q:q['proof'][0].__setitem__('rule','IMPORT_COMPONENT')))
 reject('unsupported SUBST',lambda:bad(lambda q:q['proof'][0].__setitem__('rule','SUBST')))
 reject('future MP',lambda:bad(lambda q:q['proof'][3]['args'].__setitem__(0,4)))
 reject('unmatched MP antecedent',lambda:bad(lambda q:q['proof'][3]['args'].__setitem__(1,1)))
 reject('wrong native composition arguments',lambda:bad(lambda q:q['proof'][2]['args'].reverse()))
 reject('aligned intermediate replaced by target',lambda:bad(lambda q:q['definitions'].__setitem__('AlignedIntermediateU',q['definitions']['CanonicalU9325']),source_check))
 reject('unspecialized source substituted',lambda:bad(lambda q:q['definitions'].__setitem__('SpecializedCanonicalC2U',q['definitions']['RawCanonicalC2U13199']),source_check))
 reject('unconditional canonical-U overclaim',lambda:bad(lambda q:q.__setitem__('output',q['definitions']['CanonicalU9325']),source_check))
 a=copy.deepcopy(docs['alpha_acceptance']);a['certificate']['sha256']=STAGEPINS['u_bridge'];reject('wrong previously replayed stage identity',lambda:verify_binding('alpha',a,docs['alpha_root_replay'],docs['alpha_independent_receipt']))
 badops=copy.deepcopy(docs['ops']);comp=next(x for x in badops['templates']if x['name']=='composition');comp['output']=comp['parameters'][0]
 reject('corrupted native composition conclusion',lambda:replay(badops))
 # Deliberately unsafe replacement demonstrates that alpha-renaming is material.
 @lru_cache(None)
 def unsafe(j,x,y):
  if x not in free(j):return j
  t=ts[j]
  if t[0]in('R','E'):return mk(t[0],*[num(y if ts[v][1]==x else ts[v][1])for v in t[1:]])
  if t[0]=='I':return I(unsafe(t[1],x,y),unsafe(t[2],x,y))
  v,b=s['qr'](j);return s['Q'](v,unsafe(b,x,y))
 def require(a,b):assert a==b
 reject('capture-unsafe substitution',lambda:require(unsafe(RAW,22,27),ORIGINAL))
 reject('wrong specialization variable',lambda:require(u['capture_sub'](RAW,22,28),ORIGINAL))
 reject('C1 source replaced by C2 source',lambda:require(CU,RAW))
 budget()
 report.update(status='INDEPENDENT_MODULAR_SPECIALIZED_U_TO_CANONICAL_PASS',certificate_sha256=ROOTPIN,exact_export=root['export'],source_direction='Capture-safe S(raw C2 U13199,22,27) -> raw C1 U9325',free_labels=[1,27],independent_source_reviewer_sha256=sha(usource),source_manifest_sha256='e25b94110cbf741de75b44572be947b130b3df11e18e1b31d8e48e0cab708538',source_inputs=u['inventory'],source_ancestry={'C2_root':13472,'C2_U':13199,'C2_path':c2path,'C2_polarity':c2pol,'C2_binders':c2bind,'C1_root':9457,'C1_U':9325,'C1_path':u['c1path']},specialization_capture_events=positive_capture_events,prior_attempt={'reviewer_sha256':sha(HERE/'review.py'),'receipt_sha256':sha(HERE/'review.json'),'result':'Proof checks passed; capture-event report included deliberate wrong-variable negative. Snapshot source events before negatives in this revision.'},composition_rows=5,reachable_composition_rows=5,accepted_closed_exports_consumed=exports,closed_proof_evidence=evidence,native_library_replayed=OPS,native_templates_replayed=len(native),reachable_native_rows=sum(k[0]=='native'for k in seen),reachable_primitive_rules=dict(primitive),composition_guards=len(native['composition']['guards']),composition_disequalities=len(native['composition']['disequalities']),negative_controls=negative,closed_parent_closures_replayed_in_this_run=False,combined_parent_replay_attempted=False,acceptance_records_used_as_inference_premises=False,inputs=inputs,largest_input_bytes=max(v['bytes']for v in list(inputs.values())+list(u['inventory'].values())),largest_input_terms=max(v['terms']for v in list(inputs.values())+list(u['inventory'].values())),elapsed_seconds=time.monotonic()-START,independence_disclosure='Neither alpha chain, whole-U composition nor final join was authored by this reviewer. Reviewer authored the source audit and some transitive guard/earlier input-clause proofs; these were independently replayed by root before the pinned parent acceptances.',scope='Modular finite proof using two exact previously independently/root-replayed closed proofs and freshly replayed native composition. The final five rows prove only the implication from capture-safe specialized C2 U to raw C1 U. Parent closures are not rerun together; review metadata is not an inference premise. No proof of the specialized antecedent, old H/specialization proof, surrounding C1/X0, intended-theory, machine or kernel claim.')
try:run()
except Exception as e:report.update(status='BOUNDED_REVIEW_FAILED_NOT_ACCEPTED',error=repr(e),traceback=traceback.format_exc(limit=7),elapsed_seconds=time.monotonic()-START)
raw=(json.dumps(report,indent=2)+'\n').encode();assert len(raw)<3*1048576
with OUT.open('xb')as f:f.write(raw)
print(json.dumps({k:v for k,v in report.items()if k not in('inputs','stage_evidence','source_inputs','closed_proof_evidence')},indent=2))
