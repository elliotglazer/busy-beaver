"""Build one exact P0 implication from all eleven actual proved clauses."""
from pathlib import Path
from functools import lru_cache
from datetime import datetime,timezone
from collections import Counter
import copy,hashlib,json,time,traceback
from p0_native_linked_v3 import source_context,Engine,W,sha
START=time.monotonic();HERE=Path(__file__).resolve().parent
OUT=HERE/'native-canonical-input-p0-complete-linked-certificate.json';REC=HERE/'production-receipt-v2.json'
assert not OUT.exists()and not REC.exists()
assert sha(HERE/'p0_native_linked_v3.py')=='03137697bb52fcbfb773573ec7edbbae0d42cad146b9fea350e348f5f0ac62e4'
assert sha(HERE/'assembly-inputs.json')=='07969c4aa7f9c67fc0cea38aeb27ce4ccfb9fc760770ff86170685de29a97efa'
manifest=json.loads((HERE/'assembly-inputs.json').read_text())
report={'utc':datetime.now(timezone.utc).isoformat(),'producer_sha256':sha(Path(__file__)),'verifier_sha256':sha(HERE/'p0_native_linked_v3.py'),'input_manifest_sha256':sha(HERE/'assembly-inputs.json')}
try:
 for i,receipt in manifest['acceptances'].items():
  f=W/receipt['file'];assert sha(f)==receipt['sha256'];a=json.loads(f.read_text())
  if i=='4':assert a['clauses'][4]['status']==receipt['status']and 4 in a['confirmed_complete_indices']
  else:
   assert a['status']==receipt['status']=='ACCEPTED_INDEPENDENT_FINITE_NATIVE_COMPONENT'
   assert a['certificate_sha256']==manifest['clauses'][i]['sha256']
 g=source_context();E=Engine(g,START,limit=18)
 ts,mk,I,AND,F=[g[k]for k in ['ts','mk','I','AND','F']]
 common=g['common'];target=g['tp'][-1];original=g['cp'][-1]
 left=g['clauses'](common);right=g['clauses'](target)
 assert len(left)==len(right)==11 and g['sub'](common,32,27)==common
 assert g['free'](common)==g['free'](target)=={1,26}
 originals=[7146,7178,7436,7476,7503,7537,7603,7669,7886,7992,8048]
 targets=[793,825,1092,1132,1246,1295,1361,1427,1644,1750,1806]
 assert left==[g['sub'](g['at']('canonical',j),31,26)for j in originals]
 assert right==[g['at']('fields',j)for j in targets]
 parents={'gamma'+str(i):manifest['clauses'][str(i)]for i in range(11)};parents['ops']=manifest['ops']
 rows=[]
 def add(rule,args,formula,**kw):rows.append({'rule':rule,'args':list(args),'formula':formula,**kw});return len(rows)-1
 def call(k,name,args=()):
  d=parents[k];v=E.call(d['file'],d['sha256'],name,tuple(args));return add('CALL',args,v,parent=k,export=name)
 def mp(a,b):
  x,y=g['unpack'](rows[a]['formula']);assert x==rows[b]['formula'];return add('MP',[a,b],y)
 def compose(a,b):
  x,y=g['unpack'](rows[a]['formula']);yy,z=g['unpack'](rows[b]['formula']);assert y==yy
  return mp(mp(call('ops','composition',[x,y,z]),a),b)
 def under(a,p):
  x,y=g['unpack'](rows[p]['formula']);return mp(call('ops','nativeS',[a,x,y]),mp(call('ops','k',[I(x,y),a]),p))
 def contra(p):
  x,y=g['unpack'](rows[p]['formula']);return mp(call('ops','composition',[x,y,F]),p)
 def left_and(p,b):
  x,y=g['unpack'](rows[p]['formula']);return contra(mp(call('ops','composition',[x,y,I(b,F)]),p))
 def right_and(a,p):return contra(under(a,contra(p)))
 proofs=[]
 for i in range(11):
  k='gamma'+str(i);pr=call(k,parents[k]['selector']);assert rows[pr]['formula']==I(left[i],right[i]);proofs.append(pr)
 suffix=proofs[-1];oldtail=left[-1];newtail=right[-1];stages=[]
 for i in range(9,-1,-1):
  p=compose(left_and(proofs[i],oldtail),right_and(right[i],suffix))
  oldtail=AND(left[i],oldtail);newtail=AND(right[i],newtail)
  assert rows[p]['formula']==I(oldtail,newtail)
  suffix=p;stages.append({'first_clause':i,'last_clause':10,'proof_row':p})
 assert oldtail==common and newtail==target and rows[suffix]['formula']==I(common,target)
 # Store a compact syntax DAG and explicit paid CALL/MP conjunction derivations.
 terms=[];pool={}
 @lru_cache(None)
 def put(j):
  t=ts[j];z=t if t[0]=='NUM'else(t[0],put(t[1]),put(t[2]))
  if z not in pool:pool[z]=len(terms);terms.append(list(z))
  return pool[z]
 serial=[]
 for row in rows:
  q=copy.deepcopy(row);q['formula']=put(q['formula'])
  if q['rule']=='CALL':q['args']=[put(a)for a in q['args']]
  serial.append(q)
 defs={'OriginalCanonicalP0':put(original),'CanonicalCommonP0':put(common),'IntermediateP0':put(target),'source_clauses':[put(j)for j in left],'target_clauses':[put(j)for j in right]}
 cert={'format':'complete-canonical-input-p-p0-linked-v1','export':'canonicalInputP0ToIntermediate','terms':terms,'parent_files':{k:d['file']for k,d in parents.items()},'parent_pins':{k:d['sha256']for k,d in parents.items()},'source_pins':{k:g['SOURCE'][k][1]for k in ['canonical','whole_u','fields','intake']},'source_positions':{'canonical_P0':8078,'intermediate_P0':1836,'whole_substitution':[31,26],'subsequent_substitution':[32,27],'subsequent_is_identity':True,'original_clause_positions':originals,'target_clause_positions':targets},'definitions':defs,'proof':serial,'endpoint':suffix,'output':put(I(common,target)),'conjunction_stages':stages,'scope':'Exact common canonical input P0 implies intermediate P0, preserving all eleven clauses in their right-associated order. Actual verified clause certificates are consumed through CALL, with paid native composition/k/nativeS derivations for ten conjunction maps. No enclosing P/U/X0 or machine/kernel theorem.'}
 raw=(json.dumps(cert,separators=(',',':'))+'\n').encode();assert len(raw)<3*1048576 and len(terms)<50000
 with OUT.open('xb')as f:f.write(raw)
 pin=hashlib.sha256(raw).hexdigest();saved=json.loads(OUT.read_bytes());proof=E.prove(OUT,pin)
 assert proof['formula']==I(common,target)
 # Cheap top-level controls reuse only proof objects already actually replayed.
 def check_top(c):
  assert c['parent_files']==cert['parent_files']and c['parent_pins']==cert['parent_pins']and c['source_pins']==cert['source_pins']and c['source_positions']==cert['source_positions']
  assert c['export']==cert['export']and c['definitions']==cert['definitions']and c['conjunction_stages']==cert['conjunction_stages']
  cm=g['load_dag'](c);values=[];dep=[];used={}
  for j,r in enumerate(c['proof']):
   if r['rule']=='CALL':
    k=r['parent'];v=E.call(c['parent_files'][k],c['parent_pins'][k],r['export'],tuple(cm[a]for a in r['args']));dep.append([]);used[j]=k
   else:
    assert r['rule']=='MP'and len(r['args'])==2
    a,b=r['args'];assert all(type(z)is int and 0<=z<j for z in[a,b]);x,v=g['unpack'](values[a]);assert x==values[b];dep.append([a,b])
   assert v==cm[r['formula']];values.append(v)
  assert c['endpoint']==len(values)-1 and cm[c['output']]==values[-1]==I(common,target)
  reach=set();todo=[c['endpoint']]
  while todo:
   j=todo.pop()
   if j not in reach:reach.add(j);todo.extend(dep[j])
  assert reach==set(range(len(values)))and{used[j]for j in reach if j in used}==set(parents)
 check_top(saved);neg=[]
 def reject(label,edit):
  bad=copy.deepcopy(saved);edit(bad)
  try:check_top(bad)
  except(AssertionError,KeyError,TypeError,IndexError,ValueError):neg.append(label)
  else:raise AssertionError(('invalid P0 proof accepted',label))
 reject('unpaid conjunction rule',lambda q:q['proof'][12].__setitem__('rule','AND_MAP'))
 reject('missing final clause',lambda q:q['proof'][10].update(parent='gamma9',export=parents['gamma9']['selector']))
 reject('wrong clause order',lambda q:q['definitions']['source_clauses'].reverse())
 reject('unconditional intermediate P0',lambda q:q.__setitem__('output',q['definitions']['IntermediateP0']))
 reject('forged clause hash',lambda q:q['parent_pins'].__setitem__('gamma8','0'*64))
 reject('unproved legacy endpoint alias',lambda q:q['proof'][5].__setitem__('export',{'endpoint':75,'output':829}))
 mi=next(j for j,r in enumerate(serial)if r['rule']=='MP')
 reject('future modus ponens',lambda q:q['proof'][mi]['args'].__setitem__(0,mi))
 reject('swapped modus ponens',lambda q:q['proof'][mi]['args'].reverse())
 assert len([v for v in E.metrics.values()if v['kind']=='native'])==52
 report.update(status='COMPLETE_INPUT_P0_NATIVE_LINKED_PRODUCER_PASS_PENDING_INDEPENDENT_REVIEW',certificate_sha256=pin,export=cert['export'],bytes=len(raw),terms=len(terms),working_terms=len(ts),proof_rows=len(rows),clauses_consumed=11,conjunction_maps=len(stages),parent_selectors={k:d.get('selector')for k,d in parents.items()if k!='ops'},source_positions=cert['source_positions'],source_pins=cert['source_pins'],free_labels=sorted(g['free'](common)),all_linked_rows_reachable=True,native_libraries=52,dependencies=E.files,replay_metrics=E.metrics,instantiated_disequalities=E.guard_checks,negative_controls=neg,seconds=time.monotonic()-START,scope=cert['scope'])
except(AssertionError,MemoryError,RecursionError)as ex:
 report.update(status='BOUNDED_STOP_NOT_ACCEPTED',error=str(ex),trace=[(x.name,x.lineno)for x in traceback.extract_tb(ex.__traceback__)[-5:]],seconds=time.monotonic()-START,candidate_saved=OUT.exists())
assert time.monotonic()-START<20
with REC.open('x',encoding='utf-8')as f:json.dump(report,f,indent=2);f.write('\n')
print(json.dumps({k:v for k,v in report.items()if k not in ['dependencies','replay_metrics','parent_selectors']},indent=2))
