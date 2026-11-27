"""Paid intermediate-U to hybrid-U input-field stage; exact output fields retained."""
from pathlib import Path
from functools import lru_cache
from datetime import datetime,timezone
import copy,hashlib,json,time,traceback
from input_stage_native_linked_v1 import source_context,Engine,W,sha
START=time.monotonic();H=Path(__file__).resolve().parent;OUT=H/'native-whole-u-input-stage-linked-certificate.json';REC=H/'production-receipt.json'
assert not OUT.exists()and not REC.exists()
assert sha(H/'input_stage_native_linked_v1.py')=='8d0be5b209f169162911c229c4939f7cff8e1653ab4b78ec9ab20ced0f87febf'
PARENTS={
 'input_p':{'file':'lanes/integration/q-input-p-guard-assembly/native-canonical-input-p-complete-linked-certificate.json','sha256':'af7c414e41f1e9b48043308e6156099146c258b82e94dbf0e6d029b7245b0c41','export':'canonicalInputPToIntermediate'},
 'input_well':{'file':'lanes/equality-seed/full-q-n-calculus/native-canonical-u-input-well-certificate.json','sha256':'1c9861026fb101409b8c9e9c2e54283ffed4b1f58f870a4d0eb561307d0ae067','export':'canonicalC1InputWellToIntermediateUInputWell'},
 'ops':{'file':'lanes/k-schema/viable-alternative/native-neighborhood-probe-change-certificate.json','sha256':'65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c'},
 'domain':{'file':'lanes/q-machine/viable-alternative/native-domain-probe-schema-certificate.json','sha256':'c4fbb57fa9b71ffa67c8c3b942244719b98b399e94402b8232c924db84950089'}}
report={'utc':datetime.now(timezone.utc).isoformat(),'producer_sha256':sha(Path(__file__)),'verifier_sha256':sha(H/'input_stage_native_linked_v1.py')}
try:
 g=source_context();engine=Engine(g,START,limit=23);ts=g['ts'];I=g['I'];Q=g['Q'];N=g['N'];AND=g['AND'];EX=g['EX'];unpack=g['unpack'];old,new=g['of'],g['nf'];source,target=g['old'],g['hybrid']
 assert target==g['wrap'](new[:4]+old[4:])and source==g['wrap'](old)
 assert g['fields'](target)[4:]==g['fields'](source)[4:]==old[4:]
 tail=EX(31,AND(old[4],EX(32,AND(old[5],AND(old[6],AND(old[7],old[8]))))))
 assert g['src']['whole_u_intake']['definitions']['OldExistentialOutput']>=0
 assert g['at']('whole_u_intake',g['ud']['OldExistentialOutput'])==tail
 rows=[]
 def add(rule,args,v,**kw):rows.append({'rule':rule,'args':list(args),'formula':v,**kw});return len(rows)-1
 def call(k,name,args=()):
  d=PARENTS[k];v=engine.call(d['file'],d['sha256'],name,tuple(args));return add('CALL',args,v,parent=k,export=name)
 def mp(a,b):
  x,v=unpack(rows[a]['formula']);assert x==rows[b]['formula'];return add('MP',[a,b],v)
 def gen(v,p):return add('GEN',[N(v),p],Q(v,rows[p]['formula']))
 def compose(p,q):
  a,b=unpack(rows[p]['formula']);bb,c=unpack(rows[q]['formula']);assert b==bb;return mp(mp(call('ops','composition',[a,b,c]),p),q)
 def under(a,p):
  x,y=unpack(rows[p]['formula']);return mp(call('ops','nativeS',[a,x,y]),mp(call('ops','k',[I(x,y),a]),p))
 def pre(p,b):
  x,y=unpack(rows[p]['formula']);return mp(call('ops','composition',[x,y,b]),p)
 def qlift(v,p):
  x,y=unpack(rows[p]['formula']);gp=gen(v,p);return mp(call('ops','distribution',[x,y,N(v)]),gp)
 packet=g['src']['fields'];packet_map=g['maps']['fields'];packet_rows={}
 assert packet['parent_pins']=={k:PARENTS[k]['sha256']for k in['domain','ops']}
 def exact_packet(i):
  p=packet['proofs'][i];local=[]
  assert p['name']==['input_row29','input_support30'][i]and len(p['proof'])==5 and p['endpoint']==4
  for r in p['proof']:
   if r['rule']=='CALL':j=call(r['parent'],r['export'],[packet_map[a]for a in r['args']])
   else:
    assert r['rule']=='MP';j=mp(*[local[a]for a in r['args']])
   assert rows[j]['formula']==packet_map[r['formula']];local.append(j)
  assert rows[local[-1]]['formula']==I(new[i],old[i])==packet_map[p['output']]
  packet_rows[p['name']]=local;return local[-1]
 drow=exact_packet(0);dsupport=exact_packet(1)
 p=call('input_p',PARENTS['input_p']['export']);w=call('input_well',PARENTS['input_well']['export'])
 assert rows[p]['formula']==I(new[3],old[3])and rows[w]['formula']==I(new[2],old[2])
 oldmat=I(old[2],I(old[3],tail));newmat=I(new[2],I(new[3],tail))
 pstage=under(old[2],pre(p,tail));wstage=pre(w,I(new[3],tail));matrix=compose(pstage,wstage)
 assert rows[matrix]['formula']==I(oldmat,newmat)
 support=compose(under(old[1],matrix),pre(dsupport,newmat))
 assert rows[support]['formula']==I(I(old[1],oldmat),I(new[1],newmat))
 quantified_support=qlift(30,support)
 oldinner=Q(30,I(old[1],oldmat));newinner=Q(30,I(new[1],newmat))
 rowstage=compose(under(old[0],quantified_support),pre(drow,newinner))
 assert rows[rowstage]['formula']==I(I(old[0],oldinner),I(new[0],newinner))
 final=qlift(29,rowstage);assert rows[final]['formula']==I(source,target)
 terms=[];pool={}
 @lru_cache(None)
 def put(j):
  t=ts[j];t=t if t[0]=='NUM'else(t[0],put(t[1]),put(t[2]))
  if t not in pool:pool[t]=len(terms);terms.append(list(t))
  return pool[t]
 proof=[]
 for r in rows:
  q=copy.deepcopy(r);q['formula']=put(q['formula'])
  if q['rule']=='CALL':q['args']=[put(a)for a in q['args']]
  elif q['rule']=='GEN':q['args'][0]=put(q['args'][0])
  proof.append(q)
 defs={'IntermediateU':put(source),'HybridCanonicalInputsIntermediateOutputs':put(target),'CanonicalU9325':put(g['new']),'UnchangedExistentialOutput':put(tail),'IntermediateFields':[put(x)for x in old],'CanonicalFields':[put(x)for x in new],'HybridFields':[put(x)for x in new[:4]+old[4:]]}
 cert={'format':'complete-canonical-whole-u-input-stage-linked-v1','export':'intermediateUToCanonicalInputHybrid','terms':terms,'definitions':defs,'source_pins':{k:g['SOURCE'][k][1]for k in['canonical','whole_u','fields','whole_u_intake']},'parent_files':{k:d['file']for k,d in PARENTS.items()},'parent_pins':{k:d['sha256']for k,d in PARENTS.items()},'source_domain_packet_rows':packet_rows,'stages':{'matrix':matrix,'support_body':support,'support_forall':quantified_support,'row_body':rowstage,'row_forall':final},'proof':proof,'endpoint':final,'output':put(I(source,target)),'scope':'Intermediate whole U implies the hybrid with four canonical input fields and five literal intermediate output fields. Exact input-domain packet rows are inlined with actual native calls. Input P and Well are actual recursively replayed proofs. No output-P closure, complete canonical-U bridge, machine or kernel claim.'}
 raw=(json.dumps(cert,separators=(',',':'))+'\n').encode();assert len(raw)<3*1048576 and len(terms)<50000
 OUT.open('xb').write(raw);pin=hashlib.sha256(raw).hexdigest();result=engine.prove(OUT,pin);assert result['formula']==I(source,target)
 saved=json.loads(OUT.read_bytes())
 def check(c):
  for k in['format','export','definitions','source_pins','parent_files','parent_pins','source_domain_packet_rows','stages']:assert c[k]==cert[k]
  cm=g['load_dag'](c);values=[];deps=[];calls={}
  for j,r in enumerate(c['proof']):
   rule,args=r['rule'],r['args']
   if rule=='CALL':
    k=r['parent'];v=engine.call(c['parent_files'][k],c['parent_pins'][k],r['export'],tuple(cm[a]for a in args));deps.append([]);calls[j]=k
   elif rule=='MP':
    assert len(args)==2 and all(type(a)is int and 0<=a<j for a in args);a,v=unpack(values[args[0]]);assert a==values[args[1]];deps.append(args)
   else:
    assert rule=='GEN'and len(args)==2;label,prior=args;assert 0<=prior<j and ts[cm[label]][0]=='NUM';v=g['mk']('Q',cm[label],values[prior]);deps.append([prior])
   assert v==cm[r['formula']];values.append(v)
  assert c['endpoint']==len(values)-1 and values[-1]==cm[c['output']]==I(source,target)
  seen=set();todo=[c['endpoint']]
  while todo:
   j=todo.pop()
   if j not in seen:seen.add(j);todo.extend(deps[j])
  assert seen==set(range(len(values)))and {calls[j]for j in seen if j in calls}==set(PARENTS)
 check(saved);positive_guards=engine.guard_checks;negative=[]
 def reject(label,edit):
  c=copy.deepcopy(saved);edit(c)
  try:check(c)
  except(AssertionError,KeyError,IndexError,TypeError,ValueError):negative.append(label)
  else:raise AssertionError('invalid stage accepted: '+label)
 reject('unpaid field transport',lambda c:c['proof'][12].__setitem__('rule','FIELD_MAP'))
 reject('wrong input-P export',lambda c:c['proof'][p].__setitem__('export','unprovedInputPAlias'))
 reject('forged input-P parent',lambda c:c['parent_pins'].__setitem__('input_p','0'*64))
 reject('changed output-P field',lambda c:c['definitions']['HybridFields'].__setitem__(7,c['definitions']['CanonicalFields'][7]))
 reject('dropped output union',lambda c:c['definitions']['HybridFields'].__setitem__(8,c['definitions']['HybridFields'][7]))
 reject('unconditional canonical U',lambda c:c.__setitem__('output',c['definitions']['CanonicalU9325']))
 reject('wrong domain packet provenance',lambda c:c['source_domain_packet_rows']['input_row29'].reverse())
 mi=next(j for j,r in enumerate(proof)if r['rule']=='MP');gi=next(j for j,r in enumerate(proof)if r['rule']=='GEN')
 reject('future MP',lambda c:c['proof'][mi]['args'].__setitem__(0,mi))
 reject('reversed MP',lambda c:c['proof'][mi]['args'].reverse())
 reject('wrong forall binder',lambda c:c['proof'][gi]['args'].__setitem__(0,put(N(29))))
 reject('unpaid GEN',lambda c:c['proof'][gi].__setitem__('rule','ASSUME'))
 try:engine.call(PARENTS['domain']['file'],PARENTS['domain']['sha256'],'domainFreshToProbe2',(N(29),N(29)))
 except(AssertionError,KeyError,TypeError,ValueError):negative.append('collapsed domain literal guard')
 else:raise AssertionError('collapsed guard accepted')
 for key,item in engine.files.items():assert sha(W/item['path'])==key
 report.update(status='COMPLETE_INPUT_SIDE_U_STAGE_NATIVE_PRODUCER_PASS_PENDING_REVIEW',certificate_sha256=pin,export=cert['export'],source_pins=cert['source_pins'],proof_rows=len(rows),reachable_rows=len(rows),terms=len(terms),bytes=len(raw),working_terms=len(ts),free_labels=sorted(g['free'](target)),output_fields_preserved=[4,5,6,7,8],input_domain_packet_rows=packet_rows,stages=cert['stages'],dependencies=engine.files,replay_metrics=engine.metrics,native_libraries=sum(v['kind']=='native'for v in engine.metrics.values()),linked_certificates=sum(v['kind']=='linked'for v in engine.metrics.values()),instantiated_literal_guards=positive_guards,negative_controls=negative,seconds=time.monotonic()-START,scope=cert['scope'])
except(AssertionError,MemoryError,RecursionError)as ex:
 report.update(status='BOUNDED_STOP_NOT_ACCEPTED',error=str(ex),trace=[(z.name,z.lineno)for z in traceback.extract_tb(ex.__traceback__)[-6:]],candidate_saved=OUT.exists(),seconds=time.monotonic()-START)
assert time.monotonic()-START<25
REC.open('x',encoding='utf-8').write(json.dumps(report,indent=2)+'\n')
print(json.dumps({k:v for k,v in report.items()if k not in['dependencies','replay_metrics']},indent=2))
