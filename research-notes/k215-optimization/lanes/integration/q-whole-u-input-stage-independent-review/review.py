"""Independent input-side whole-U audit with full input-P legacy closure."""
from pathlib import Path
from functools import lru_cache
from collections import Counter
from datetime import datetime,timezone
import ast,copy,hashlib,json,time,traceback
START=time.monotonic();HERE=Path(__file__).resolve().parent;W=HERE.parents[2]
OUT=HERE/'review.json';assert not OUT.exists()
ROOT=W/'lanes/integration/q-input-p-guard-assembly/native-canonical-input-p-complete-linked-certificate.json'
ROOTPIN='af7c414e41f1e9b48043308e6156099146c258b82e94dbf0e6d029b7245b0c41'
P0PIN='1b5f8ffe3dc49d982638bffddf004c75b5c84617ca32036fa9fc16f0b338afc9'
GUARDPIN='b0003ea4a494ad0a8c5a61b98534b7fe5f86835a153034658afee52e2fb7db5f'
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
 validate(ROOT,ROOTPIN);root=documents[P0PIN];get=at[P0PIN];fullroot=documents[ROOTPIN];guardroot=documents[GUARDPIN]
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
 # Recover the full enclosing P independently from the actual U input fields.
 sg=s['g'];originalP,firstP,alignedP,targetP=(sg[k]for k in('P','first','aligned','T'))
 assert originalP==cx(8084)and targetP==cf(1842)
 assert free(originalP)==free(firstP)==free(alignedP)==free(targetP)=={1,29}
 cp,mp=s['pf'](alignedP),s['pf'](targetP)
 assert cp[:2]==mp[:2]==(26,27)and cp[-1]==common and mp[-1]==target
 d0,e0,w0,b0,c0=cp[2:];d1,e1,w1,b1,c1=mp[2:]
 enclosing=W/'lanes/integration/q-canonical-input-p-enclosing/enclosing-input-p-intake.json'
 assert sha(enclosing)=='26c524f2f972c11b5bf4c5863bd69750dd720f1d706d95e4e3e584d05a84bdb4'
 ei=json.loads(enclosing.read_bytes());eg=reader(ei)
 FULLDEFS={'CanonicalInputP8084':originalP,'FirstOuterAlignedP':firstP,'BothOuterAlignedP':alignedP,'IntermediateInputP1842':targetP}
 GUARDEFS={'BothOuterAlignedP':alignedP,'IntermediateInputP1842':targetP,'RetainedCanonicalDomain26':d0,'RetainedCanonicalDomain27':e0,'IntermediateDomain26':d1,'IntermediateDomain27':e1,'RetainedCanonicalWell':w0,'IntermediateWell307':w1,'RetainedCanonicalSubset':b0,'IntermediateSubset408':b1,'CanonicalCommonP0':c0,'IntermediateP0_1836':c1,'RetainedGuardMatrix':I(w0,I(b0,c0)),'IntermediateGuardMatrix':I(w1,I(b1,c1))}
 assert all(eg(ei['definitions'][k])==v for k,v in FULLDEFS.items())
 assert all(eg(ei['definitions'][k])==v for k,v in GUARDEFS.items())
 sourcepins={'canonical_X0':sg['PINS']['canonical'][1],'intermediate_U':sg['PINS']['whole_u'][1],'field_intake':sg['PINS']['fields'][1],'enclosing_intake':sha(enclosing)}
 def check_complete_source(c):
  z=reader(c)
  assert c['format']=='complete-canonical-input-p-original-chain-linked-v1'and c['export']=='canonicalInputPToIntermediate'
  assert c['source_pins']==sourcepins
  assert c['source_positions']=={'canonical_input_p':8084,'intermediate_input_p':1842,'outer_alignment':[[31,26],[32,27]],'free_labels':[1,29]}
  assert {k:z(j)for k,j in c['definitions'].items()}==FULLDEFS
  assert len(c['proof'])==9 and c['endpoint']==8 and z(c['output'])==I(originalP,targetP)
  assert c['parent_pins']=={'outer_first':'695220cb721324e88e548d155bec441d46a335a9dcee8adc685fe8b5b743d7d3','outer_second':'54da3fefab400aa9fe2e436cb93fc52cd47fe0195d96be54ee2f7ad8ddb36022','guard_assembly':GUARDPIN,'ops':OPS}
  for j,(parent,conclusion)in enumerate([('outer_first',I(originalP,firstP)),('outer_second',I(firstP,alignedP)),('guard_assembly',I(alignedP,targetP))]):
   row=c['proof'][j];assert row['rule']=='CALL'and row['parent']==parent and row['args']==[]and z(row['formula'])==conclusion
 def check_guard_source(c):
  z=reader(c)
  assert c['format']=='complete-canonical-input-p-guard-assembly-linked-v1'and c['export']=='canonicalInputPAlignedToIntermediate'
  assert c['source_pins']==sourcepins
  assert c['source_positions']=={'original_input_p':8084,'target_input_p':1842,'outer_alignment':[[31,26],[32,27]],'original_well':4246,'target_well':307,'original_subset':7117,'target_subset':408,'original_p0':8078,'target_p0':1836,'intermediate_domain_probes':[27,28],'retained_domain_probes':[32,33]}
  assert {k:z(j)for k,j in c['definitions'].items()}==GUARDEFS
  assert len(c['proof'])==55 and c['endpoint']==54 and z(c['output'])==I(alignedP,targetP)
  assert c['parent_pins']=={'p0':P0PIN,'well':'58e1a9e0c39c54299237cc72f1ed58ac00af3b705e8f0ae81c4c9d2f5b286fd3','subset':'f17e2073259d05058de83c062b9cbf6b698cbd21a16c1eff606281db978e19a6','domain':DOMAIN,'ops':OPS}
  for parent,want in [('p0',I(common,target)),('well',I(w1,w0)),('subset',I(b1,b0))]:
   rows=[r for r in c['proof']if r['rule']=='CALL'and r['parent']==parent]
   assert len(rows)==1 and rows[0]['args']==[]and z(rows[0]['formula'])==want
 check_complete_source(fullroot);check_guard_source(guardroot)
 assert len(native)==56 and len(proved)-len(native)==15
 # Prove that every root and linked row is consumed, then follow native CALLs.
 reached=set();todo=[(ROOTPIN,None,fullroot['endpoint'])];primitive=Counter();reachable_calls=Counter()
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
 used_by_pin=Counter(p for p,n,j in reached if n is None)
 assert used_by_pin[ROOTPIN]==9 and used_by_pin[GUARDPIN]==55 and used_by_pin[P0PIN]==161
 linked_consumption=[]
 for pin in refs:
  total=len(documents[pin]['proof']);used=used_by_pin[pin];assert total==used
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
 def linked_bad(edit,pin=P0PIN):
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
 def full_source_bad(edit):
  q=copy.deepcopy(fullroot);edit(q);check_complete_source(q)
 reject('full input-P wrong intermediate definition',lambda:full_source_bad(lambda q:q['definitions'].__setitem__('IntermediateInputP1842',q['definitions']['BothOuterAlignedP'])))
 reject('full input-P unproved first outer export',lambda:linked_bad(lambda q:q['proof'][0].__setitem__('export','unprovedOuter'),ROOTPIN))
 reject('guard assembly unproved P0 export',lambda:linked_bad(lambda q:next(r for r in q['proof']if r['rule']=='CALL'and r['parent']=='p0').__setitem__('export','unprovedP0'),GUARDPIN))
 reject('guard assembly Well/Subset supplier exchanged',lambda:linked_bad(lambda q:next(r for r in q['proof']if r['rule']=='CALL'and r['parent']=='well').__setitem__('parent','subset'),GUARDPIN))
 budget()
 # Independently reconstruct the whole-U stage from full raw syntax.
 STAGEPIN='da484db855b0eef9a0edc9161f1cbbf771da28b484878e8861e2a882c4416b32'
 STAGE=W/'lanes/integration/q-whole-u-input-stage/native-whole-u-input-stage-linked-certificate.json'
 STAGEPARENTS={'input_p':ROOTPIN,'input_well':'1c9861026fb101409b8c9e9c2e54283ffed4b1f58f870a4d0eb561307d0ae067','ops':OPS,'domain':DOMAIN}
 STAGEFILES={'input_p':'lanes/integration/q-input-p-guard-assembly/native-canonical-input-p-complete-linked-certificate.json','input_well':'lanes/equality-seed/full-q-n-calculus/native-canonical-u-input-well-certificate.json','ops':FALLBACK['ops'],'domain':FALLBACK['domain']}
 oldU=s['IU'];newU=cx(9325);NEG=lambda a:I(a,F);AND=lambda a,b:NEG(I(a,NEG(b)));EX=lambda z,a:NEG(Q(z,NEG(a)))
 def ualld(j,z):
  v,b=pair(j,'Q');assert ts[v]==('NUM',z);return pair(b)
 def uexd(j,z):
  q,f=pair(j);assert f==F;v,b=pair(q,'Q');assert ts[v]==('NUM',z);b,f=pair(b);assert f==F;return both(b)
 def ufields(j):
  dr,j=ualld(j,29);ds,j=ualld(j,30);w,j=pair(j);p,output=pair(j);dt,j=uexd(output,31);du,j=uexd(j,32);wt,j=both(j);pt,union=both(j)
  return [dr,ds,w,p,dt,du,wt,pt,union],output
 old,unchanged=ufields(oldU);new,_=ufields(newU)
 assert old==[cf(j)for j in[6,12,172,1842,1845,1848,1863,2923,2951]]
 assert new==[cx(j)for j in[723,728,3209,8084,1006,1011,4246,9292,9301]]
 def uwrap(f):
  out=EX(31,AND(f[4],EX(32,AND(f[5],AND(f[6],AND(f[7],f[8]))))))
  return Q(29,I(f[0],Q(30,I(f[1],I(f[2],I(f[3],out))))))
 assert uwrap(old)==oldU and uwrap(new)==newU
 mix=new[:4]+old[4:];hybrid=uwrap(mix);assert ufields(hybrid)==(mix,unchanged)and free(hybrid)==free(oldU)=={1,27}
 @lru_cache(None)
 def allpaths(j):
  if j==newU:return ((),)
  t=ts[j]
  if t[0]not in('I','Q'):return ()
  return tuple((side,)+p for side in([2]if t[0]=='Q'else[1,2])for p in allpaths(t[side]))
 cpaths=allpaths(cx(9457));assert len(cpaths)==1;sign=1;j=cx(9457);cbound=[]
 for side in cpaths[0]:
  t=ts[j]
  if t[0]=='I'and side==1:sign=-sign
  if t[0]=='Q':cbound.append(ts[t[1]][1]);assert side==2
  j=t[side]
 assert j==newU and sign==1 and 27 in cbound
 INTAKE=W/'lanes/integration/q-whole-u-source-intake/whole-u-intake.json';IPIN='073b833410a8c00011cf241d7728bb6e12717a158f726bd86a2df10032349c5a';assert sha(INTAKE)==IPIN
 ic=json.loads(INTAKE.read_bytes());ir=reader(ic);assert ir(ic['definitions']['IntermediateU'])==oldU and ir(ic['definitions']['CanonicalU9325'])==newU
 FIELDS=W/'lanes/equality-seed/full-q-n-calculus/native-canonical-u-four-domain-arrows-certificate.json';FPIN='d351c71ffa9284031520e3801c45c9e21d50dab69a8b1865bc78304cb41a3148';assert sha(FIELDS)==FPIN
 fc=json.loads(FIELDS.read_bytes());fr=reader(fc)
 assert fc['parent_pins']=={'domain':DOMAIN,'ops':OPS}
 UDEFS={'IntermediateU':oldU,'HybridCanonicalInputsIntermediateOutputs':hybrid,'CanonicalU9325':newU,'UnchangedExistentialOutput':unchanged,'IntermediateFields':old,'CanonicalFields':new,'HybridFields':mix}
 USOURCE={'canonical':sg['PINS']['canonical'][1],'whole_u':sg['PINS']['whole_u'][1],'fields':FPIN,'whole_u_intake':IPIN}
 stage_markers={'matrix':22,'support_body':31,'support_forall':34,'row_body':43,'row_forall':46}
 oldm=I(old[2],I(old[3],unchanged));newm=I(new[2],I(new[3],unchanged))
 stage_wants={'matrix':I(oldm,newm),'support_body':I(I(old[1],oldm),I(new[1],newm)),'support_forall':I(Q(30,I(old[1],oldm)),Q(30,I(new[1],newm))),'row_body':I(I(old[0],Q(30,I(old[1],oldm))),I(new[0],Q(30,I(new[1],newm)))),'row_forall':I(oldU,hybrid)}
 def stage_source_check(c):
  rr=reader(c)
  assert c['format']=='complete-canonical-whole-u-input-stage-linked-v1'and c['export']=='intermediateUToCanonicalInputHybrid'
  assert c['parent_pins']==STAGEPARENTS and c['parent_files']==STAGEFILES and c['source_pins']==USOURCE
  expected={k:[rr(x)for x in v]if isinstance(v,list)else rr(v)for k,v in c['definitions'].items()};assert expected==UDEFS
  assert len(c['proof'])==47 and c['endpoint']==46 and rr(c['output'])==I(oldU,hybrid)
  assert c['source_domain_packet_rows']=={'input_row29':list(range(5)),'input_support30':list(range(5,10))}
  assert c['stages']==stage_markers
  # Match all copied CALL formulas, arguments and adjusted MP references.
  for n,name in enumerate(['input_row29','input_support30']):
   orig=fc['proofs'][n];assert orig['name']==name and len(orig['proof'])==5
   assert fr(orig['output'])==I(new[n],old[n]);offset=5*n
   for k,r in enumerate(orig['proof']):
    rrw=c['proof'][offset+k];assert rrw['rule']==r['rule']and rr(rrw['formula'])==fr(r['formula'])
    if r['rule']=='CALL':assert rrw['parent']==r['parent']and rrw['export']==r['export']and [rr(a)for a in rrw['args']]==[fr(a)for a in r['args']]
    else:assert rrw['args']==[a+offset for a in r['args']]
  for name,index in stage_markers.items():assert rr(c['proof'][index]['formula'])==stage_wants[name]
  for rowid,parent,exp,want in [(10,'input_p','canonicalInputPToIntermediate',I(new[3],old[3])),(11,'input_well','canonicalC1InputWellToIntermediateUInputWell',I(new[2],old[2]))]:
   row=c['proof'][rowid];assert row['rule']=='CALL'and row['parent']==parent and row['export']==exp and row['args']==[]and rr(row['formula'])==want
  assert [ts[rr(r['args'][0])][1]for r in c['proof']if r['rule']=='GEN']==[30,29]
 stage=read_pinned(STAGE,STAGEPIN);stage_source_check(stage);validate(STAGE,STAGEPIN)
 assert proved[STAGEPIN]['output']==I(oldU,hybrid)
 assert len(native)==57 and len(refs)==16
 # Every linked row and every declared dependency must actually be consumed.
 reached=set();todo=[(STAGEPIN,None,stage['endpoint'])];primitive=Counter();reachable_calls=Counter()
 while todo:
  key=todo.pop()
  if key in reached:continue
  reached.add(key);pin,name,j=key
  if len(reached)%5000==0:budget()
  if name is None:todo.extend(proved[pin]['edges'][j])
  else:
   row=native[pin][name]['proof'][j];kind,args=row['rule'],row['args']
   if kind=='CALL':ex=args[0];reachable_calls[ex]+=1;todo.append((pin,ex,native[pin][ex]['endpoint']))
   elif kind=='MP':todo.extend((pin,name,k)for k in args)
   elif kind=='GEN':todo.append((pin,name,args[1]))
   else:primitive[kind]+=1
 used_by_pin=Counter(p for p,n,j in reached if n is None);assert used_by_pin[STAGEPIN]==47
 linked_consumption=[]
 for pin in refs:
  total=len(documents[pin]['proof']);assert total==used_by_pin[pin]
  linked_consumption.append({'sha256':pin,'rows':total,'reachable_rows':used_by_pin[pin]})
 assert {p for p,n,j in reached}==set(documents)
 assert not(set(primitive)-{'R8','H1','H2','H3','H4','H5','H6','SYM','GATE_Q218'})
 def stage_bad(edit,source_check=True):
  c=copy.deepcopy(stage);edit(c)
  if source_check:stage_source_check(c)
  else:linked_check(c,STAGEPIN,refs[STAGEPIN])
 def reverse_stage(c,full=False):
  d=c['definitions'];a,b=(d['IntermediateU'],d['CanonicalU9325'])if full else(d['HybridCanonicalInputsIntermediateOutputs'],d['IntermediateU'])
  term=['I',a,b]
  if term not in c['terms']:c['terms'].append(term)
  c['output']=c['terms'].index(term)
 reject('U stage wrong source fields',lambda:stage_bad(lambda c:c['definitions']['IntermediateFields'].__setitem__(3,c['definitions']['CanonicalFields'][3])))
 reject('U stage altered existential output',lambda:stage_bad(lambda c:c['definitions']['HybridFields'].__setitem__(7,c['definitions']['CanonicalFields'][7])))
 reject('U stage missing full input P',lambda:stage_bad(lambda c:c['definitions']['CanonicalFields'].__setitem__(3,c['definitions']['CanonicalFields'][2])))
 reject('U stage reversed implication',lambda:stage_bad(reverse_stage))
 reject('U stage overclaims canonical U',lambda:stage_bad(lambda c:reverse_stage(c,True)))
 reject('U stage fabricated Well pin',lambda:stage_bad(lambda c:c['parent_pins'].__setitem__('input_well','0'*64)))
 reject('U stage wrong copied domain direction',lambda:stage_bad(lambda c:c['proof'][1]['args'].reverse()))
 reject('U stage wrong input-P export',lambda:stage_bad(lambda c:c['proof'][10].__setitem__('export','unprovedInputP'),False))
 reject('U stage forbidden IMPORT_COMPONENT',lambda:stage_bad(lambda c:c['proof'][10].update(rule='IMPORT_COMPONENT',component='input_p'),False))
 reject('U stage forbidden substitution',lambda:stage_bad(lambda c:c['proof'][10].__setitem__('rule','SUBST'),False))
 reject('U stage future MP',lambda:stage_bad(lambda c:c['proof'][2]['args'].__setitem__(0,2),False))
 reject('U stage future GEN',lambda:stage_bad(lambda c:c['proof'][32]['args'].__setitem__(1,32),False))
 reject('U stage actual domain guard invalid',lambda:stage_bad(lambda c:c['proof'][1]['args'].__setitem__(1,c['proof'][1]['args'][0]),False))
 uwn=STAGEPARENTS['input_well'];bad=copy.deepcopy(documents[uwn]);bad['templates'][-1]['disequalities'].pop(0)
 reject('U stage actual input-Well guard deleted',lambda:replay(bad))
 budget()
 authorprefixes=('lanes/integration/q-gamma8-complete/','lanes/integration/q-gamma9-complete/','lanes/integration/q-input-p-outer/')
 authorpins={p for p,v in inventory.items()if v['path'].startswith(authorprefixes)}
 report.update(status='INDEPENDENT_COMPLETE_INPUT_P_SOURCE_NATIVE_LINKED_AND_CONSUMPTION_PASS',certificate_sha256=ROOTPIN,source_prefix_sha256=sha(src),checkpoint_sha256=sha(checkpoint),native_checker_sha256=sha(checker),native_row_semantics_sha256=sha(nr),exact_export=fullroot['export'],source_direction='Canonical input-P8084 -> intermediate input-P1842',free_labels=[1,29],full_P_definitions_checked=True,guard_definitions_checked=True,enclosing_intake_sha256=sha(enclosing),P0_support_substitution_32_to_27_is_literal_identity=True,clause_count=11,right_associated_conjunction_maps=10,root_rows=9,reachable_root_rows=9,guard_rows=55,reachable_guard_rows=55,P0_rows=161,reachable_P0_rows=161,unique_native_libraries=len(native),linked_proofs=len(refs),native_replays=replays,linked_consumption=linked_consumption,reachable_rows_total=len(reached),reachable_primitive_rules=dict(primitive),negative_controls=negative,legacy_import_whitelist=LEGACY,inventory=list(inventory.values()),source_grammar=clause_grammar,reviewer_authored_dependencies=[inventory[p]for p in authorpins if p in inventory],independence_limitation='Reviewer authored the reused Gamma3 complete proof, its four listed components, and the input-P Subset leaf. This audit uses separate source and linked semantics; root independent replay remains required.',largest_artifact_bytes=max(x['bytes']for x in inventory.values()),largest_artifact_terms=max(x['terms']for x in inventory.values()),elapsed_seconds=time.monotonic()-START,scope='Complete exact original input-P implication only. No full U/X0, literal-machine or kernel theorem. No producer linked-checker import, proof-tree or numeral expansion.')
 report.update(status='INDEPENDENT_WHOLE_U_INPUT_STAGE_SOURCE_NATIVE_CONSUMPTION_PASS',certificate_sha256=STAGEPIN,exact_export=stage['export'],source_direction='IntermediateU -> hybrid U with canonical first four input fields and five unchanged intermediate output fields',free_labels=[1,27],root_rows=47,reachable_root_rows=47,input_P_root_rows=9,canonical_C1_path=list(cpaths[0]),canonical_C1_U_polarity=1,source_domain_rows_matched_exactly=True,all_five_outputs_literal=True,whole_U_source_intake_sha256=IPIN,base_independent_input_P_reviewer_sha256='cfd727503bbbb81c14af324e9e2b3166413c7835153baf52e3014d364ce5ea40',reviewer_authored_dependencies=[inventory[p]for p in authorpins],independence_limitation='Reviewer previously authored input Gamma8/Gamma9 components and input-P outer alignments consumed here, plus the source-only whole-U intake and the separate output-stage proof. This audit imports no stage-producer verifier and reconstructs raw U directly, but root independent replay remains required.',elapsed_seconds=time.monotonic()-START,scope='Exact input-side hybrid U implication and actual input-P dependency closure only. No output-stage replay, complete original-to-canonical U bridge, C1/X0, theory, machine or kernel claim.')
try:run()
except Exception as exc:report.update(status='BOUNDED_REVIEW_FAILED_NOT_ACCEPTED',error=repr(exc),traceback=traceback.format_exc(limit=6),elapsed_seconds=time.monotonic()-START)
raw=(json.dumps(report,indent=2)+'\n').encode();assert len(raw)<3*1048576
with OUT.open('xb')as f:f.write(raw)
print(json.dumps({k:v for k,v in report.items()if k not in('inventory','source_grammar','native_replays','linked_consumption','reviewer_authored_dependencies')},indent=2))
