"""Scoped independent regression of guarded emitter context caching."""
from pathlib import Path
from datetime import datetime,timezone
import hashlib,importlib.util,json
HERE=Path(__file__).resolve().parent;ROOT=HERE.parents[2]
M=ROOT/'lanes/logical-basis/bb195-metatheory'
p=M/'emit-bounded-native-rows-guarded.py'
PIN='de2757298faf560429a0f4bed1c788d72e03f65412f25c9740f4a2a84b23a479'
assert hashlib.sha256(p.read_bytes()).hexdigest()==PIN
sp=importlib.util.spec_from_file_location('guarded_emitter_independent_review',p)
m=importlib.util.module_from_spec(sp);sp.loader.exec_module(m)
limits=m.LIMITS.copy()
e=m.Emitter();key=('primitiveMembershipVacuity',(1,2,1));fails=[]
for attempt in range(2):
 try:e.context(*key)
 except AssertionError:fails.append(attempt)
 else:raise AssertionError('Invalid guard retry accepted')
 assert key not in e.contexts and e.next_context==attempt+1
assert {ctx for ctx,t in e.evalcache}=={0,1}
valid=e.context('primitiveMembershipVacuity',(1,2,3))
assert valid[0]==2 and e.next_context==3
assert all(e.evaluate(a,valid)!=e.evaluate(b,valid) for a,b in m.SC['primitiveMembershipVacuity']['disequalities'])
assert e.context('primitiveMembershipVacuity',(1,2,3))is valid and e.next_context==3
# Failed order comparisons likewise cannot cache an invalid environment.
e2=m.Emitter()
for _ in range(2):
 try:e2.context('step2',(0,2,1,0))
 except AssertionError:pass
 else:raise AssertionError('Invalid dominance retry accepted')
assert not e2.contexts and e2.next_context==2
# Canonical object sharing and pre-multiplication guards remain in force.
e3=m.Emitter();a=e3.remember(int('1'+'0'*4000,2));b=e3.remember(int('1'+'0'*4000,2))
assert a is b and e3.value_bits==4001
try:e3.I(1<<40000,0)
except m.Limit as ex:assert ex.info['kind']=='constructor_preflight'
else:raise AssertionError('Preflight cap missing')
# One tiny bounded success, no files in the producer lane and no full root run.
e4=m.Emitter();root=e4.emit('rAtomSecondReverse',(2,3,1));rows,prov,X,w,root=e4.finish(root)
old=json.loads((M/'emitted-interned-actual_capture_atomic_reverse.json').read_text())
assert rows==[[int(v,16)for v in r]for r in old['rows_hex']]
assert w==old['width'] and X.to_bytes((X.bit_length()+7)//8,'little')==(M/'emitted-interned-actual_capture_atomic_reverse.bin').read_bytes()
assert m.LIMITS==limits
r={'utc':datetime.now(timezone.utc).isoformat(),'status':'INDEPENDENT_GUARDED_EMITTER_CACHE_FIX_PASS','emitter_sha256':PIN,
 'invalid_freshness_retries_rejected':2,'invalid_order_retries_rejected':2,'failed_context_ids_retained_only_in_evalcache':[0,1],
 'valid_context_id':valid[0],'successful_context_reuse_checked':True,'canonical_value_interning_checked':True,
 'constructor_preflight_checked':True,'tiny_packet_identical':True,'caps_changed':False,'full_capture_rerun':False,
 'scope':'Guard-cache fix and one tiny unchanged success only; no claim of unrestricted emitter totality.'}
(HERE/'bounded-native-emission-guarded-independent-check.json').write_text(json.dumps(r,indent=2)+'\n',encoding='utf-8')
print(json.dumps(r))
