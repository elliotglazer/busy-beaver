"""Bounded independent check of actual Q218/R00 primitive packets."""
from pathlib import Path
from datetime import datetime,timezone
import ast,copy,hashlib,importlib.util,json
H=Path(__file__).resolve().parent;ROOT=H.parents[2];T=ROOT/'lanes/k-schema/viable-alternative';M=ROOT/'lanes/logical-basis/bb195-metatheory'
pins={'native-q218-r00-emitter-integration.txt':'3ceb6de13542afd98f44347058b70fa0ce6499cab606b9d86a3324f1b7a7e38a','q218-r00-v1-emitter-results.json':'9512a9c919005a4a3c24f9eabaeea6d806e10d52609eb393a88d7583cdade194','emit-native-q218-r00-v1.py':'62fc1382cb199044210c4f8e0a7a207cfca1c76433909047654f22931687c1cf','packed-native-proof-q218-r00-v1.py':'eb9537dc55b8df6b5cf39dec79e3ffbac6cfd624803dba56b10d2159a61f9248','test_emit_native_q218_r00_v1.py':'c742c55fe9129e6d71c8625582575d6353de27b37d2aa553814b4de23a23991d'}
for f,v in pins.items():assert hashlib.sha256((T/f).read_bytes()).hexdigest()==v
original=M/'packed-native-proof-bounded.py';assert hashlib.sha256(original.read_bytes()).hexdigest()=='0ce79792750944a13ca292667bb912b4f31239b4fd0704a24f14ccd3959db81f'
def module(path,name):
 spec=importlib.util.spec_from_file_location(name,path);m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m);return m
old=module(original,'independent_original_219');original_gate=old.GATE
new=module(T/'packed-native-proof-q218-r00-v1.py','independent_version_218');em=module(T/'emit-native-q218-r00-v1.py','independent_emitter_218')
assert em.PIN=='32de16c03f1fd67c9542166c1edefae5bea3f47b51a65f6dbfd33751b2505612'
# Compare every old function, not just checks on saved packets.
def funcs(p):return {s.name:ast.dump(s,include_attributes=False) for s in ast.parse(p.read_text()).body if isinstance(s,ast.FunctionDef)}
f0,f1=funcs(original),funcs(T/'packed-native-proof-q218-r00-v1.py');assert f0.keys()==f1.keys()
changed=[k for k in f0 if f0[k]!=f1[k]];assert changed==['GATE','main']
for k in ['MAX_BITS','MAX_ROWS','AX','MP','GEN','ARITY']:assert getattr(old,k)==getattr(new,k)
# Patch exactly the already reviewed fixed head8 formula in an ORIGINAL reader.
def gate218(a,b,c):
 ev=old.I(old.E(a,b),old.Q(c,old.E(a,b)))
 mv=old.I(old.R(a,b),old.Q(c,old.R(a,b)))
 return old.N(old.I(old.CADJ(a,b),old.I(ev,old.N(mv))))
old.GATE=gate218
source=ROOT/'lanes/q-machine/viable-alternative/q-full218/source.sites.json'
assert hashlib.sha256(source.read_bytes()).hexdigest()=='70cfd2c7fb18e49ac47d0e2ce9b578f4d3ef69943a8bad1efd72d167cea5ddfd'
for a,b,c in [(0,0,1),(0,1,2),(1,0,2)]:assert gate218(a,b,c)==new.GATE(a,b,c)
report=json.loads((T/'q218-r00-v1-emitter-results.json').read_text());saved={};observed=[]
for item in report['cases']:
 if item['status']!='EMITTED_AND_VALID218_CHECKED':continue
 rb=(T/item['row_file']).read_bytes();pb=(T/item['packet_file']).read_bytes()
 assert len(rb)<1<<20 and len(pb)<1<<20
 assert hashlib.sha256(rb).hexdigest()==item['row_sha256'] and hashlib.sha256(pb).hexdigest()==item['packet_sha256']
 r=json.loads(rb);rows=[[int(v,16) for v in line] for line in r['rows_hex']];w=r['width'];X=int.from_bytes(pb,'little')
 assert w==item['width'] and len(rows)==item['rows'] and X.bit_length()==item['packet_bits']
 assert r['source_certificate_sha256']==em.PIN and r['source_pin']==em.CERT['source_pin']
 assert X.bit_length()<=1<<21 and len(rows)<=128 and all(len(line)==12 for line in rows)
 assert all(type(v)is int and v>=0 and v.bit_length()<=65536 for line in rows for v in line)
 # Decode independently by Euclidean radix division, including high tail.
 nfields=4+12*len(rows);radix=1<<w;digits=[];y=X
 for _ in range(nfields):y,d=divmod(y,radix);digits.append(d)
 assert y==0 and digits[:4]==[len(rows),w,*r['roots']]
 assert digits[4:]==[v for line in rows for v in line]
 expected=[rows[k][2] for k in r['roots'] if k<len(rows)]
 assert old.check(X,w)==new.check(X,w)==expected
 assert all(old.row_valid(rows,i) for i in range(len(rows))) and all(line[0] in [0,1,2] for line in rows)
 saved[item['case']]=(item,rows,X,w,r['roots'][0])
 observed.append({'case':item['case'],'rows':len(rows),'width':w,'packet_bits':X.bit_length(),'original_validator_with_only_Q218_Gate':True})
assert len(saved)==4 and saved['r00_erasure'][1][saved['r00_erasure'][4]][2]==16
# Genuine distinction between the two head8 predicates.
i,rs,X,w,k=saved['gate218'];old.GATE=original_gate;assert old.check(X,w) is None;old.GATE=gate218
wrong=copy.deepcopy(rs);wrong[0][2]=original_gate(0,0,1);wx,ww=old.pack(wrong);assert old.check(wx,ww) is None
# Reproduce exactly the four small successful packets, without writing any.
reproduced=[]
for label,(item,rows,X,w,root) in saved.items():
 e=em.Emitter();name=item['template'];args=item['actuals'];row=item['source_row']
 if label=='r00_erasure':
  before=e.emit(name,args,2);nr=len(e.rows);k=e.emit(name,args,row)
  assert k==before and len(e.rows)==nr and len(e.aliases)==1 and e.aliases[0]['primitive_rows_added_by_alias']==0
 else:k=e.emit(name,args,row)
 rs,prov,x,ww,rr=e.finish(k);assert (rs,x,ww,rr)==(rows,X,w,root)
 assert old.check(x,ww)==[rs[rr][2]];reproduced.append(label)
# Bounded failure preflight, with no call to finish and no output file.
e=em.Emitter()
try:e.emit('asDomainEmptyAxiom',(1,2,3,4))
except em.Limit as ex:
 assert ex.info['kind']=='constructor_preflight' and ex.info['upper_bits']==71235 and ex.info['limit']==65536
 fullcap=ex.info;assert not e.rows and max(v.bit_length() for v in e.values)<=65536
else:raise AssertionError('expected bounded full-empty stop')
# Retry failed guards: nothing is committed to the reusable context cache.
e=em.Emitter();retry=[]
for j in range(2):
 try:e.emit('oldGateFromQ218',(0,0,0),0)
 except AssertionError:assert not e.contexts and not e.rows;retry.append(e.next_context)
 else:raise AssertionError('failed guard accepted')
assert retry==[1,2]
# Normalization is restricted, including beneath a Q label or formula slot.
mini=[['NUM',0],['NUM',1],['VAR','x','a'],['R',0,0],['I',0,0],['R',2,2],['R',0,1],['Q',3,2],['Q',1,2],['Q',2,3],['Q',2,1]]
ids=em.r00_normal_ids(mini);assert ids[3]==ids[1] and ids[7]==ids[8] and ids[9]==ids[10]
assert ids[4]!=ids[0] and ids[5]!=ids[1] and ids[6]!=ids[1]
negative=[]
def reject_packet(label,rs):
 xx,ww=old.pack(rs);assert old.check(xx,ww) is None;negative.append(label)
for label in ['alias_tag','forward_MP','forward_GEN','wrong_conclusion','padding','failed_GATE','failed_rho']:
 if label=='alias_tag':rs=copy.deepcopy(saved['r00_erasure'][1]);rs[0][0]=3
 elif label in ['forward_MP','wrong_conclusion']:
  rs=copy.deepcopy(saved['mp'][1]);j=next(j for j,r in enumerate(rs) if r[0]==1)
  if label=='forward_MP':rs[j][3]=j
  else:rs[j][2]+=1
 elif label=='forward_GEN':rs=copy.deepcopy(saved['gen'][1]);j=next(j for j,r in enumerate(rs) if r[0]==2);rs[j][3]=j
 elif label=='padding':rs=copy.deepcopy(saved['mp'][1]);rs[0][10]=1
 elif label=='failed_GATE':rs=copy.deepcopy(saved['gate218'][1]);rs[0][8]=0
 else:rs=[old.ax(9,0,0,0,0)];rs[0][9]=1
 reject_packet(label,rs)
_,rs,X,w,_=saved['mp'];assert old.check(X+(1<<w),w) is None;negative.append('wrong_width')
# Cap checks remain bounded and do not modify source or saved artifacts.
caps=[]
for field,value,action in [('rows',0,lambda e:e.emit('oldGateFromQ218',(0,0,1),0)),('seconds',0,lambda e:e.remember(1)),('numeral_bits',16,lambda e:e.emit('oldGateFromQ218',(0,0,1),0)),('contexts',0,lambda e:e.emit('step3',(1,2,3,0,1))),('unique_value_bits',0,lambda e:e.remember(1)),('evaluations',0,lambda e:e.emit('nativeZeroIrreflexivityCodeIdentity',())),('packet_bits',1,lambda e:e.finish(e.emit('truthAliasVacuity',(1,),4)))]:
 prior=em.LIMITS[field];em.LIMITS[field]=value
 try:
  try:action(em.Emitter())
  except em.Limit as ex:caps.append({'field':field,'kind':ex.info['kind']})
  else:raise AssertionError(('cap failed',field))
 finally:em.LIMITS[field]=prior
out={'utc':datetime.now(timezone.utc).isoformat(),'status':'INDEPENDENT_Q218_R00_NUMERIC_INTEGRATION_PASS','pins':pins,'unchanged_original_validator_functions':[k for k in f0 if k not in changed],'unchanged_validator_constants':['MAX_BITS','MAX_ROWS','AX','MP','GEN','ARITY'],'packet_checks':observed,'small_emissions_exactly_reproduced':reproduced,'full_as_empty_preflight':fullcap,'failed_guard_attempt_ids':retry,'negative_packets':negative,'cap_controls':caps,'scope':'Four actual bounded numeric packets and successful-return invariant; no full AS-empty emission, unbounded totality, kernel or literal-machine claim.'}
f=H/'q218-r00-emitter-independent-check.json';assert not f.exists();f.write_text(json.dumps(out,indent=2)+'\n');print(json.dumps(out))
