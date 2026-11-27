"""Independent full-source and recursive native/linked input-P0 audit."""
from pathlib import Path
from functools import lru_cache
from collections import Counter
from datetime import datetime,timezone
import ast,copy,hashlib,json,time,traceback
START=time.monotonic();HERE=Path(__file__).resolve().parent;W=HERE.parents[2]
OUT=HERE/'review.json';assert not OUT.exists()
ROOT=W/'lanes/integration/q-input-p0-complete/native-canonical-input-p0-complete-linked-certificate.json'
ROOTPIN='1b5f8ffe3dc49d982638bffddf004c75b5c84617ca32036fa9fc16f0b338afc9'
G5='eaffb80b79305c73f258a934ef57058eff95deaddf69b4e86d8d46f9c9f3261d'
LEGACY={'inner_domains':'0a8a8092e79c9e514aba4be2db2b16a768ccac109b3105553a27976b3cacce31','parameter_domains':'08051c118e36fbc17f6e3ee7b29eb5b66e5817fb7aeed7953e1b5bdabe274a57'}
DOMAIN='c4fbb57fa9b71ffa67c8c3b942244719b98b399e94402b8232c924db84950089';OPS='65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c'
FALLBACK={'domain':'lanes/q-machine/viable-alternative/native-domain-probe-schema-certificate.json','ops':'lanes/k-schema/viable-alternative/native-neighborhood-probe-change-certificate.json'}
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
report={'utc':datetime.now(timezone.utc).isoformat(),'reviewer_sha256':sha(Path(__file__))}
def budget():assert time.monotonic()-START<24.5,'bounded independent review deadline'
def run():
 global ts,mk,num,I,Q,F,at,documents,proved,native,refs,inventory,replays
 # Independently authored source reconstruction and full grammar only.
 src=W/'lanes/integration/q-canonical-output-p-intake/intake.py';assert sha(src)=='309b3cc393188cd2d3c43863f15312f134a8996010a79871dff97ec7412dff2f'
 body=[]
 for st in ast.parse(src.read_text(encoding='utf-8-sig')).body:
  if isinstance(st,ast.Assign)and any(isinstance(t,ast.Name)and t.id=='npool'for t in st.targets):break
  body.append(st)
 s={'__file__':str(src)};exec(compile(ast.Module(body=body,type_ignores=[]),str(src),'exec'),s)
 ts=s['ts'];mk=s['mk'];num=s['num'];I=s['I'];Q=s['Q'];F=s['F'];free=s['free'];sub=s['sub'];pair=s['pair'];both=s['both'];cx=s['cx'];cf=s['cf'];reader=s['reader']
 common=sub(cx(8078),31,26);target=cf(1836)
 assert sub(common,32,27)==common and free(common)==free(target)=={1,26}
 sources=s['clauses'](common);targets=s['clauses'](target)
 original_ids=[7146,7178,7436,7476,7503,7537,7603,7669,7886,7992,8048]
 target_ids=[793,825,1092,1132,1246,1295,1361,1427,1644,1750,1806]
 assert sources==[sub(cx(j),31,26)for j in original_ids]and targets==[cf(j)for j in target_ids]
 clause_grammar=[]
 for n,(a,b)in enumerate(zip(sources,targets)):
  clause_grammar.append({'index':n,'source':s['parse_clause'](a,n,26),'target':s['parse_clause'](b,n,26)})
 # Anchor all eleven supplied certificates in the root's accepted checkpoint.
 checkpoint=W/'review/checkpoint-20261119T024853Z-q-eleven-clauses-and-guards.json'
 assert sha(checkpoint)=='fe747251f01a27b78af24b4fe2b7a4e9093a732406bd54b7e5166d2d9ff16391'
 accepted=json.loads(checkpoint.read_bytes());assert accepted['canonical_input_P']['accepted_complete_clause_indices']==list(range(11))
 oldintake=W/'lanes/equality-seed/full-q-n-calculus/canonical-input-p-p0-source-intake.json'
 assert sha(oldintake)=='a0e3fad7dd2ec7f5bff5d6b370597bc290d7f5eb5609fcbf691d147ebe01107d'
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
  if files is None:
   assert pin in LEGACY.values()and pins=={'domain':DOMAIN,'ops':OPS};files=FALLBACK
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
    if pp in native:result=native_instance(pp,ex,actual);edge=[(pp,ex,documents[pp]['templates'][[z['name']for z in documents[pp]['templates']].index(ex)]['endpoint'])]
    else:
     pc=documents[pp];assert not actual
     if isinstance(ex,str):assert pc.get('export')==ex
     else:assert isinstance(ex,dict)and ex=={'endpoint':pc['endpoint'],'output':pc['output']}
     result=proved[pp]['output'];edge=[(pp,None,pc['endpoint'])]
   elif kind=='IMPORT_COMPONENT':
    key=row['component'];assert pin==G5 and key in LEGACY and parent_refs.get(key)==LEGACY[key]and args==[]
    pp=parent_refs[key];assert pp in proved and pp not in native
    assert documents[pp]['parent_pins']=={'domain':DOMAIN,'ops':OPS}
    result=proved[pp]['output'];edge=[(pp,None,documents[pp]['endpoint'])]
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
   pp=parents(c,pin);refs[pin]={key:pair[1]for key,pair in pp.items()}
   for key,(p,ppin)in pp.items():validate(p,ppin)
   proved[pin]=linked_check(c,pin,refs[pin])
  inflight.remove(pin)
 validate(ROOT,ROOTPIN);root=documents[ROOTPIN];get=at[ROOTPIN]
 def source_check(c):
  get=reader(c)
  assert c['export']=='canonicalInputP0ToIntermediate'
  assert c['source_pins']=={'canonical':s['g']['PINS']['canonical'][1],'whole_u':s['g']['PINS']['whole_u'][1],'fields':s['g']['PINS']['fields'][1],'intake':sha(oldintake)}
  assert c['source_positions']=={'canonical_P0':8078,'intermediate_P0':1836,'whole_substitution':[31,26],'subsequent_substitution':[32,27],'subsequent_is_identity':True,'original_clause_positions':original_ids,'target_clause_positions':target_ids}
  d=c['definitions'];assert set(d)=={'OriginalCanonicalP0','CanonicalCommonP0','IntermediateP0','source_clauses','target_clauses'}
  assert get(d['OriginalCanonicalP0'])==cx(8078)and get(d['CanonicalCommonP0'])==common and get(d['IntermediateP0'])==target
  assert [get(j)for j in d['source_clauses']]==sources and [get(j)for j in d['target_clauses']]==targets
  assert get(c['output'])==I(common,target)
  assert len(c['proof'])==161 and c['endpoint']==160
  expected_pins={f'gamma{n}':accepted['all_clause_pins_revalidated'][str(n)]['sha256']for n in range(11)};expected_pins['ops']=OPS;assert c['parent_pins']==expected_pins
  for n in range(11):
   r=c['proof'][n];assert r['rule']=='CALL'and r['parent']==f'gamma{n}'and r['args']==[]and get(r['formula'])==I(sources[n],targets[n])
  # Rebuild all ten right-associated conjunction tails from source nodes.
  left,right=sources[-1],targets[-1]
  assert len(c['conjunction_stages'])==10
  for stage,n in zip(c['conjunction_stages'],range(9,-1,-1)):
   left=s['BOTH'](sources[n],left);right=s['BOTH'](targets[n],right)
   assert stage=={'first_clause':n,'last_clause':10,'proof_row':25+15*(9-n)}
   assert get(c['proof'][stage['proof_row']]['formula'])==I(left,right)
  assert left==common and right==target
 source_check(root)
 assert len(native)==52 and len(proved)-len(native)==13
 # Prove that every root and linked row is consumed, then follow native CALLs.
 reached=set();todo=[(ROOTPIN,None,root['endpoint'])];primitive=Counter();reachable_calls=Counter()
 while todo:
  key=todo.pop()
  if key in reached:continue
  reached.add(key);pin,name,j=key
  if name is None:todo.extend(proved[pin]['edges'][j])
  else:
   row=native[pin][name]['proof'][j];kind=row['rule'];args=row['args']
   if kind=='CALL':ex=args[0];reachable_calls[ex]+=1;todo.append((pin,ex,native[pin][ex]['endpoint']))
   elif kind=='MP':todo.extend((pin,name,k)for k in args)
   elif kind=='GEN':todo.append((pin,name,args[1]))
   else:primitive[kind]+=1
 assert sum(pin==ROOTPIN for pin,name,j in reached)==161
 linked_consumption=[]
 for pin in refs:
  total=len(documents[pin]['proof']);used=sum(p==pin and n is None for p,n,j in reached);assert total==used
  linked_consumption.append({'sha256':pin,'rows':total,'reachable_rows':used})
 assert not(set(primitive)-{'R8','H1','H2','H3','H4','H5','H6','SYM','GATE_Q218'})
 negative=[]
 def reject(label,fn):
  budget()
  try:fn()
  except(AssertionError,KeyError,IndexError,ValueError,TypeError):negative.append(label)
  else:raise AssertionError('corruption accepted: '+label)
 def source_bad(edit):
  q=copy.deepcopy(root);edit(q);source_check(q)
 def linked_bad(edit,pin=ROOTPIN):
  q=copy.deepcopy(documents[pin]);edit(q);linked_check(q,pin,refs[pin])
 reject('omitted source clause',lambda:source_bad(lambda q:q['definitions']['source_clauses'].pop()))
 reject('wrong clause ordering',lambda:source_bad(lambda q:q['definitions']['target_clauses'].reverse()))
 reject('unconditional P0 overclaim',lambda:source_bad(lambda q:q.__setitem__('output',q['definitions']['IntermediateP0'])))
 reject('wrong original clause',lambda:source_bad(lambda q:q['source_positions']['original_clause_positions'].__setitem__(0,7178)))
 reject('wrong clause consumed',lambda:linked_bad(lambda q:q['proof'][1].__setitem__('parent','gamma0')))
 reject('unproved export name',lambda:linked_bad(lambda q:q['proof'][0].__setitem__('export','notProved')))
 reject('arbitrary root IMPORT_COMPONENT',lambda:linked_bad(lambda q:q['proof'][0].update(rule='IMPORT_COMPONENT',component='gamma0')))
 reject('unproved raw SUBST',lambda:linked_bad(lambda q:q['proof'][0].__setitem__('rule','SUBST')))
 reject('future MP reference',lambda:linked_bad(lambda q:next(r for r in q['proof']if r['rule']=='MP')['args'].__setitem__(0,161)))
 reject('arbitrary Gamma5 component',lambda:linked_bad(lambda q:next(r for r in q['proof']if r['rule']=='IMPORT_COMPONENT').__setitem__('component','outer'),G5))
 reject('Gamma5 imported component pin changed',lambda:linked_bad(lambda q:q['parent_pins'].__setitem__('inner_domains',LEGACY['parameter_domains']),G5))
 reject('wrong legacy component export coordinates',lambda:linked_bad(lambda q:q['proof'][5]['export'].__setitem__('endpoint',75)))
 reject('legacy inner domain invalid GEN',lambda:linked_bad(lambda q:next(r for r in q['proof']if r['rule']=='GEN')['args'].__setitem__(1,len(q['proof'])),LEGACY['inner_domains']))
 nativepin=documents[root['parent_pins']['gamma0']]['parent_pins']['witness'];badnative=copy.deepcopy(documents[nativepin]);assert badnative['templates'][-1]['disequalities'];badnative['templates'][-1]['disequalities'].pop(0)
 reject('actual reached native witness guard deleted',lambda:replay(badnative))
 budget()
 authorpins={'2a0b0e22af0f1342395d9146a9e374b6452395e847458d87e836a04f0d0f5452','67e3cd3d7e121185acda77292c568a3021f75d651895b60b5647dc6fbf8b52c4','79e60377136bc9cccea71f38bae8202542cbfad8d3d84469d2da03e68eb3a76f','14136c288d8889aac2b9dba0b12265aa8b26792c13d18af4a0eec328f8c30548','7ff599793cf890ca7e4e5ed7f0e969d617c97f66e88a353e3fd2e78af5a41c47'}
 report.update(status='INDEPENDENT_INPUT_P0_SOURCE_NATIVE_LINKED_AND_CONSUMPTION_PASS',certificate_sha256=ROOTPIN,source_prefix_sha256=sha(src),checkpoint_sha256=sha(checkpoint),native_checker_sha256=sha(checker),native_row_semantics_sha256=sha(nr),exact_export=root['export'],source_direction='S(canonical P0_8078,31,26) -> intermediate P0_1836',free_labels=[1,26],support_substitution_32_to_27_is_literal_identity=True,clause_count=11,right_associated_conjunction_maps=10,root_rows=161,reachable_root_rows=161,unique_native_libraries=len(native),linked_proofs=len(refs),native_replays=replays,linked_consumption=linked_consumption,reachable_rows_total=len(reached),reachable_primitive_rules=dict(primitive),negative_controls=negative,legacy_import_whitelist=LEGACY,inventory=list(inventory.values()),source_grammar=clause_grammar,reviewer_authored_dependencies=[inventory[p]for p in authorpins if p in inventory],independence_limitation='Reviewer authored the reused Gamma3 complete proof and its four listed components. This audit uses separate source and linked semantics; root independent replay remains required.',largest_artifact_bytes=max(x['bytes']for x in inventory.values()),largest_artifact_terms=max(x['terms']for x in inventory.values()),elapsed_seconds=time.monotonic()-START,scope='Complete exact input-P0 implication only. No enclosing input-P/U/X0, literal-machine or kernel theorem. No producer linked-checker import, proof-tree or numeral expansion.')
try:run()
except Exception as exc:report.update(status='BOUNDED_REVIEW_FAILED_NOT_ACCEPTED',error=repr(exc),traceback=traceback.format_exc(limit=6),elapsed_seconds=time.monotonic()-START)
raw=(json.dumps(report,indent=2)+'\n').encode();assert len(raw)<3*1048576
with OUT.open('xb')as f:f.write(raw)
print(json.dumps({k:v for k,v in report.items()if k not in('inventory','source_grammar','native_replays','linked_consumption','reviewer_authored_dependencies')},indent=2))
