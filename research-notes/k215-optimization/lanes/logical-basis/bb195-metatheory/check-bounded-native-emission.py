"""Small negative controls and saved-packet replay, without regenerating outputs."""
from pathlib import Path
from datetime import datetime,timezone
import hashlib,importlib.util,json
H=Path(__file__).resolve().parent;p=H/'emit-bounded-native-rows-interned.py'
assert hashlib.sha256(p.read_bytes()).hexdigest()=='7f1220d889b00eea340b40f96a9648e9f640dd496f66d211e9bd986bddbb1ba1'
s=importlib.util.spec_from_file_location('emit',p);m=importlib.util.module_from_spec(s);s.loader.exec_module(m)
negative=[]
for name,thunk in [
 ('numeric_order_guard',lambda:m.Emitter().emit('step2',(0,2,1,0))),
 ('numeric_freshness_guard',lambda:m.Emitter().emit('primitiveMembershipVacuity',(1,2,1))),
 ('numeral_cap',lambda:m.Emitter().remember(1<<65536)),
 ('constructor_preflight_cap',lambda:m.Emitter().I(1<<40000,0))]:
 try:thunk()
 except (AssertionError,m.Limit):negative.append(name)
 else:raise AssertionError(('accepted invalid case',name))
for kind in ['HYP','SUBST']:
 old=m.SC['step1']['proof'][0]['rule'];m.SC['step1']['proof'][0]['rule']=kind
 try:
  try:m.Emitter().emit('step1',(1,2,3))
  except AssertionError:negative.append('forbidden_'+kind)
  else:raise AssertionError('accepted forbidden row')
 finally:m.SC['step1']['proof'][0]['rule']=old
old=m.SC['step3']['proof'][2]['args'];m.SC['step3']['proof'][2]['args']=[2,1]
try:
 try:m.Emitter().emit('step3',(1,2,3,0,1))
 except AssertionError:negative.append('forward_MP')
 else:raise AssertionError('accepted forward MP')
finally:m.SC['step3']['proof'][2]['args']=old
old=m.LIMITS['unique_value_bits'];m.LIMITS['unique_value_bits']=10
try:
 try:m.Emitter().remember(1024)
 except m.Limit:negative.append('aggregate_retained_bits')
 else:raise AssertionError('accepted aggregate overflow')
finally:m.LIMITS['unique_value_bits']=old
# Equal large values really return the canonical object retained in the cache.
e=m.Emitter();a=e.remember(int('1'+'0'*4000,2));b=e.remember(int('1'+'0'*4000,2));assert a is b and e.value_bits==4001
replayed=[]
r=json.loads((H/'bounded-native-emission-interned-results.json').read_text())
for case in r['cases']:
 if case['status']!='EMITTED_AND_PRIMITIVE_CHECKED':continue
 data=(H/case['row_file']).read_bytes();packet=(H/case['packet_file']).read_bytes()
 assert hashlib.sha256(data).hexdigest()==case['row_sha256'];assert hashlib.sha256(packet).hexdigest()==case['packet_sha256']
 obj=json.loads(data);rows=[[int(v,16)for v in row]for row in obj['rows_hex']];X=int.from_bytes(packet,'little');e=m.Emitter()
 assert m.packed.unpack(X,obj['width'])==(rows,tuple(obj['roots']))
 assert m.packed.check(X,obj['width'])==[rows[obj['roots'][0]][2]]
 replayed.append(case['case'])
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'BOUNDED_EMITTER_NEGATIVES_AND_SAVED_PACKET_REPLAY_PASS','emitter_sha256':hashlib.sha256(p.read_bytes()).hexdigest(),'negative_controls':negative,'canonical_equal_integer_interning':True,'saved_packets_replayed':replayed,'scope':'Bounded actual packet replay and failure controls. No full capture proof or general emitter theorem.'}
p=H/'bounded-native-emission-controls.json';assert not p.exists();p.write_text(json.dumps(report,indent=2)+'\n',encoding='utf-8');print(json.dumps(report,indent=2))