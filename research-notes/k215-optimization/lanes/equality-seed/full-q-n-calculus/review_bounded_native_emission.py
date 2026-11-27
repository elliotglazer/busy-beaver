"""Independent tiny-packet replay and exact source/provenance inspection.
No full capture emission, producer main, or cap increase is performed.
"""
from pathlib import Path
from datetime import datetime,timezone
from functools import lru_cache
import copy,hashlib,importlib.util,json
HERE=Path(__file__).resolve().parent;ROOT=HERE.parents[2]
META=ROOT/'lanes/logical-basis/bb195-metatheory';THEORY=ROOT/'lanes/k-schema/viable-alternative'
PINS={'bounded-native-emission-handoff.txt':'4179768f295ebe944cd0ad97a804250170b3b3c3f89308e3fc0e2effbf978125',
 'emit-bounded-native-rows-interned.py':'7f1220d889b00eea340b40f96a9648e9f640dd496f66d211e9bd986bddbb1ba1',
 'bounded-native-emission-interned-results.json':'d43b04b418d19e404fbdd6a8c186776a0d1b1cf8dd45d7fe3bd8fd20e979c4d2'}
for f,h in PINS.items():assert hashlib.sha256((META/f).read_bytes()).hexdigest()==h
raw=(THEORY/'native-positive-recursive-example.json').read_bytes()
assert hashlib.sha256(raw).hexdigest()=='e398e92f09116b6b99b437c531b55e8da7d73e03069a02a4182c89648f878fb4'
C=json.loads(raw);SC={t['name']:t for t in C['templates']};TERMS=C['terms']

def I(a,b):
 assert type(a)is int and type(b)is int and min(a,b)>=0
 assert max(a.bit_length(),b.bit_length())<=4096
 z=2*(a+b)*(a+b+1)+4*b;assert z.bit_length()<=4096;return z

def Q(x,a):return I(a,x)+2

def R(x,y):return I(x,y)+1

def E(x,y):return I(x,y)+3

def rowcheck(rows,i):
 r=rows[i];assert len(r)==12 and all(type(x)is int and x>=0 for x in r)
 tag,head,f,p,q,g,a,b,c,u,z0,z1=r;assert z0==z1==0
 if tag==0:
  assert p==q==g==0
  if head==4:assert u==0;expected=I(E(a,b),I(R(c,a),R(c,b)))
  else:
   assert head==9 and u<=a
   expected=I(I(I(c,u),a),I(I(a,c),I(b,c)))
  assert f==expected
 elif tag==1:
  assert head==g==a==b==c==u==0 and p<i and q<i
  assert rows[p][2]==I(rows[q][2],f)
 else:
  assert tag==2 and head==q==a==b==c==u==0 and p<i
  assert f==Q(g,rows[p][2])

def verify(rows,roots):
 assert roots==[len(rows)-1,len(rows)]
 for i in range(len(rows)):rowcheck(rows,i)
 todo=[roots[0]];reachable=set()
 while todo:
  k=todo.pop()
  if k in reachable:continue
  reachable.add(k);r=rows[k]
  if r[0]==1:todo+=r[3:5]
  elif r[0]==2:todo.append(r[3])
 assert reachable==set(range(len(rows)))
 return rows[roots[0]][2]

def source_value(node,name,actuals):
 par=SC[name]['parameters'];assert len(par)==len(actuals);env=dict(zip(par,actuals))
 @lru_cache(None)
 def val(t):
  if t in env:return env[t]
  n=TERMS[t]
  if n[0]=='NUM':return n[1]
  assert n[0]!='VAR'
  a,b=val(n[1]),val(n[2])
  return Q(a,b)if n[0]=='Q'else I(a,b)+{'I':0,'R':1,'E':3}[n[0]]
 return val(node)

report=json.loads((META/'bounded-native-emission-interned-results.json').read_text())
checked=[];saved=[]
for case in report['cases']:
 if case['status']!='EMITTED_AND_PRIMITIVE_CHECKED':continue
 data=(META/case['row_file']).read_bytes();packet=(META/case['packet_file']).read_bytes()
 assert hashlib.sha256(data).hexdigest()==case['row_sha256']
 assert hashlib.sha256(packet).hexdigest()==case['packet_sha256']
 obj=json.loads(data);rows=[[int(v,16)for v in r]for r in obj['rows_hex']]
 w=obj['width'];X=int.from_bytes(packet,'little');assert X.to_bytes((X.bit_length()+7)//8,'little')==packet
 assert 4<=w<=122 and w*(4+12*len(rows))<=2097152
 mask=(1<<w)-1
 fields=[(X>>(w*j))&mask for j in range(4+12*len(rows))]
 assert fields[:4]==[len(rows),w,*obj['roots']]
 assert fields[4:]==[v for r in rows for v in r]and X>>(w*len(fields))==0
 conclusion=verify(rows,obj['roots']);assert conclusion==int(case['root_conclusion_hex'],16)
 # Each retained row's source formula agrees under its recorded actual values.
 for r,p in zip(rows,obj['provenance']):
  args=[int(v,16)for v in p['instantiation']];s=SC[p['template']];j=p['source_row']
  assert source_value(s['proof'][j]['formula'],s['name'],args)==r[2]
  for u,v in s['guards']:assert source_value(u,s['name'],args)<=source_value(v,s['name'],args)
  for u,v in s.get('disequalities',[]):assert source_value(u,s['name'],args)!=source_value(v,s['name'],args)
 name=case['template'];s=SC[name];j=s['endpoint']if case['selected_source_row']is None else case['selected_source_row']
 assert source_value(s['proof'][j]['formula'],name,case['actuals'])==conclusion
 checked.append({'case':case['case'],'rows':len(rows),'width':w,'bytes':len(packet),'conclusion':conclusion})
 saved.append((rows,obj['roots']))
# Exact same-term pruning evidence, checked without an emitter invocation.
s=SC['rAtomSecondReverse'];assert s['endpoint']==28 and s['proof'][13]['rule']=='H4'
assert s['proof'][13]['formula']==s['proof'][28]['formula']
todo=[28];seen=set()
while todo:
 k=todo.pop()
 if k in seen:continue
 seen.add(k);r=s['proof'][k]
 if r['rule']=='MP':todo+=r['args']
 elif r['rule']=='GEN':todo.append(r['args'][1])
assert 13 in seen
negative=[]
for name in('wrong_conclusion','forward_reference','unused_nonzero','failed_rho8_guard'):
 rows,roots=copy.deepcopy(saved[0])
 if name=='wrong_conclusion':rows[-1][2]+=1
 elif name=='forward_reference':rows[-1][3]=len(rows)-1
 elif name=='unused_nonzero':rows[0][11]=1
 else:rows[0][9]=rows[0][6]+1
 try:verify(rows,roots)
 except AssertionError:negative.append(name)
 else:raise AssertionError(('Bad packet rows accepted',name))
# Do not rerun full capture. Its receipt records the deliberate cap boundary.
failure=report['cases'][-1]
assert failure['status']=='STOPPED_AT_EXPLICIT_RESOURCE_CAP'
assert failure['limit']['lower_bits']==100814 and failure['limit']['limit']==65536
assert failure['stats']['emitted_before_final_pruning']==0
# Small guard-cache failure diagnostic, no emission or output file creation.
p=META/'emit-bounded-native-rows-interned.py'
sp=importlib.util.spec_from_file_location('bounded_emission_under_review',p)
m=importlib.util.module_from_spec(sp);sp.loader.exec_module(m)
e=m.Emitter();failed=False
try:e.context('primitiveMembershipVacuity',(1,2,1))
except AssertionError:failed=True
assert failed
second=e.context('primitiveMembershipVacuity',(1,2,1))
assert second[0]==0 # Confirms that a failed instance must be discarded.
result={'utc':datetime.now(timezone.utc).isoformat(),'status':'INDEPENDENT_SAVED_NATIVE_PACKETS_PASS_ONE_SHOT_EMITTER_SCOPE',
 'pins':PINS,'saved_packets':checked,'root_reachable_pruning_checked':True,'negative_controls':negative,
 'guard_failure_cache_caveat_reproduced':True,'full_capture_attempt_rerun':False,'caps_increased':False,
 'scope':'All three saved packets and source conclusions pass independent arithmetic/rule replay. Current emitter instances must be discarded after any exception. Uniform mathematical emission remains separate.'}
(HERE/'bounded-native-emission-independent-check.json').write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
print(json.dumps(result))
