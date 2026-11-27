"""Versioned bounded numeric emission from the accepted Q218/AS-empty105 certificate.
CODE_ALIAS_R00 is exact metadata erasure, never a new primitive row.
No proof-tree expansion. All final rows use the exact12-field primitive format.
"""
from pathlib import Path
from datetime import datetime,timezone
from collections import Counter
import hashlib,json,importlib.util,time
H=Path(__file__).resolve().parent;ROOT=H.parents[2]
SOURCE=ROOT/'lanes/logical-basis/bb195-metatheory/native-as-domain-empty-certificate.json'
PIN='32de16c03f1fd67c9542166c1edefae5bea3f47b51a65f6dbfd33751b2505612'
raw=SOURCE.read_bytes();assert hashlib.sha256(raw).hexdigest()==PIN
CERT=json.loads(raw);TERMS=CERT['terms'];SC={s['name']:s for s in CERT['templates']};ORDER={s['name']:i for i,s in enumerate(CERT['templates'])}
assert all(r['rule'] in {'CALL','MP','GEN','R8','H1','H2','H3','H4','H5','H6','SYM','GATE_Q218','CODE_ALIAS_R00'} for s in SC.values() for r in s['proof'])
PACKED_PATH=H/'packed-native-proof-q218-r00-v1.py'
PACKED_PIN='eb9537dc55b8df6b5cf39dec79e3ffbac6cfd624803dba56b10d2159a61f9248'
def load_packed():
 assert hashlib.sha256(PACKED_PATH.read_bytes()).hexdigest()==PACKED_PIN
 sp=importlib.util.spec_from_file_location('private_q218_packed',PACKED_PATH)
 mod=importlib.util.module_from_spec(sp);sp.loader.exec_module(mod);return mod
assert CERT['source_pin']=='70cfd2c7fb18e49ac47d0e2ce9b578f4d3ef69943a8bad1efd72d167cea5ddfd'

def r00_normal_ids(terms):
 # Canonical DAG identifiers, not recursively expanded or recursively hashed trees.
 pool={};ids=[]
 for j,t in enumerate(terms):
  assert isinstance(t,list) and t
  if t[0]=='NUM':
   assert len(t)==2 and type(t[1]) is int and t[1]>=0;key=tuple(t)
  elif t[0]=='VAR':
   assert len(t)==3 and all(type(x) is str for x in t[1:]);key=tuple(t)
  else:
   assert len(t)==3 and t[0] in {'I','Q','R','E'}
   assert all(type(k)is int and 0<=k<j for k in t[1:])
   a,b=ids[t[1]],ids[t[2]]
   key=('NUM',1) if t[0]=='R' and a==b==pool.get(('NUM',0),-1) else (t[0],a,b)
  if key not in pool:pool[key]=len(pool)
  ids.append(pool[key])
 return ids
NORMAL_IDS=r00_normal_ids(TERMS)
def validate_alias(cert,name,j,normals=None):
 table={s['name']:s for s in cert['templates']};s=table[name]
 assert type(j)is int and 0<=j<len(s['proof'])
 row=s['proof'][j];assert row['rule']=='CODE_ALIAS_R00'
 a=row['args'];assert isinstance(a,list) and len(a)==1
 assert type(a[0])is int and 0<=a[0]<j
 ids=r00_normal_ids(cert['terms']) if normals is None else normals
 prior=s['proof'][a[0]]['formula'];out=row['formula']
 assert type(prior)is int and type(out)is int and 0<=prior<len(ids) and 0<=out<len(ids)
 assert ids[prior]==ids[out], 'Not the exact closed-R00 normalization'
 return a[0]
for _s in CERT['templates']:
 for _j,_r in enumerate(_s['proof']):
  if _r['rule']=='CODE_ALIAS_R00':validate_alias(CERT,_s['name'],_j,NORMAL_IDS)

LIMITS={'rows':128,'numeral_bits':65536,'unique_value_bits':8*1024*1024,'evaluations':10000,'contexts':2048,'proof_depth':160,'packet_bits':1<<21,'seconds':12.0}
HEAD={**{'H'+str(i):i for i in range(1,7)},'SYM':7,'GATE_Q218':8,'R8':9}

class Limit(Exception):
 def __init__(self,kind,**info):self.info={'kind':kind,**info};super().__init__(str(self.info))

class Emitter:
 def __init__(self):
  self.rows=[];self.provenance=[];self.values={};self.value_bits=0;self.evalcache={};self.contexts={};self.rowcache={};self.conclusions={};self.reuses=Counter();self.prunes=[];self.last_location=None;self.evaluations=0;self.next_context=0;self.started=time.monotonic();self.aliases=[]
  self.packed=load_packed();self.packed.I=self.I # Isolated validator instance; same polynomial, tighter caps.
 def budget_time(self):
  if time.monotonic()-self.started>LIMITS['seconds']:raise Limit('time_seconds',limit=LIMITS['seconds'])
 def remember(self,v):
  self.budget_time()
  assert type(v)is int and v>=0
  bits=max(1,v.bit_length())
  if bits>LIMITS['numeral_bits']:raise Limit('numeral_bits',bits=bits,location=self.last_location)
  if v not in self.values:
   if self.value_bits+bits>LIMITS['unique_value_bits']:raise Limit('aggregate_value_bits',next_total=self.value_bits+bits)
   self.values[v]=v;self.value_bits+=bits
  return self.values[v]
 def I(self,a,b):
  s=a+b;k=s.bit_length();upper=2*k+3
  if upper>LIMITS['numeral_bits']:
   raise Limit('constructor_preflight',upper_bits=upper,lower_bits=2*k if s else 1,limit=LIMITS['numeral_bits'],location=self.last_location)
  return self.remember(2*s*(s+1)+4*b)
 def context(self,name,actuals):
  assert name in SC;par=SC[name]['parameters'];assert len(par)==len(actuals)
  actuals=tuple(self.remember(x) for x in actuals);key=(name,actuals)
  if key not in self.contexts:
   if self.next_context>=LIMITS['contexts']:raise Limit('contexts')
   for x in actuals:self.remember(x)
   ctx=self.next_context;self.next_context+=1
   env=(ctx,dict(zip(par,actuals)))
   for a,b in SC[name]['guards']:assert self.evaluate(a,env)<=self.evaluate(b,env)
   for a,b in SC[name].get('disequalities',[]):assert self.evaluate(a,env)!=self.evaluate(b,env)
   self.contexts[key]=env
  return self.contexts[key]
 def evaluate(self,t,env,depth=0):
  if depth>LIMITS['proof_depth']:raise Limit('term_depth')
  ctx,m=env;key=(ctx,t)
  if key in self.evalcache:return self.evalcache[key]
  self.evaluations+=1
  if self.evaluations>LIMITS['evaluations']:raise Limit('evaluations')
  a=TERMS[t]
  if t in m:v=m[t]
  elif a[0]=='NUM':v=a[1]
  else:
   assert a[0] in {'I','Q','R','E'},('unbound variable',a)
   x=self.evaluate(a[1],env,depth+1);y=self.evaluate(a[2],env,depth+1)
   if a[0]=='Q':v=self.I(y,x)+2
   else:v=self.I(x,y)+{'I':0,'R':1,'E':3}[a[0]]
  v=self.remember(v);self.evalcache[key]=v;return v
 def reachable(self,s,j):
  todo=[j];out=set()
  while todo:
   k=todo.pop()
   if k in out:continue
   out.add(k);r=s['proof'][k]
   if r['rule']=='MP':todo.extend(r['args'])
   elif r['rule']=='GEN':todo.append(r['args'][1])
   elif r['rule']=='CODE_ALIAS_R00':todo.append(r['args'][0])
  return out
 def append(self,row,where):
  for v in row:self.remember(v)
  f=row[2]
  if f in self.conclusions:self.reuses['numeric_conclusion_after_dependencies']+=1;return self.conclusions[f]
  if len(self.rows)>=LIMITS['rows']:raise Limit('rows')
  i=len(self.rows);self.rows.append(row)
  assert self.packed.row_valid(self.rows,i),('invalid primitive row',where)
  self.provenance.append(where);self.conclusions[f]=i;return i
 def emit(self,name,actuals=(),row=None,depth=0,path=()):
  if depth>LIMITS['proof_depth']:raise Limit('proof_depth')
  env=self.context(name,actuals);s=SC[name];j=s['endpoint'] if row is None else row
  assert 0<=j<len(s['proof']);key=(env[0],j)
  if key in self.rowcache:self.reuses['same_source_instance']+=1;return self.rowcache[key]
  self.last_location={'template':name,'row':j};r=s['proof'][j]
  # Check exact alias provenance BEFORE any numeric-conclusion shortcut.
  prior=validate_alias(CERT,name,j,NORMAL_IDS) if r['rule']=='CODE_ALIAS_R00' else None
  out=self.evaluate(r['formula'],env)
  if prior is not None:
   v=self.emit(name,actuals,prior,depth+1,path)
   assert self.rows[v][2]==out
   self.aliases.append({'template':name,'source_row':j,'prior_source_row':prior,'primitive_reference':v,'primitive_rows_added_by_alias':0})
   self.reuses['exact_closed_R00_alias']+=1;self.rowcache[key]=v;return v
  if out in self.conclusions:
   self.reuses['numeric_conclusion_before_dependencies']+=1;self.rowcache[key]=self.conclusions[out];return self.conclusions[out]
  where={'template':name,'source_row':j,'instantiation':[hex(x) for x in actuals],'call_path':list(path)}
  # Safe pruning: use an actual root-reachable closed primitive AX row with
  # EXACTLY the same symbolic conclusion under the same numeric environment.
  if r['rule'] in {'CALL','MP','GEN'}:
   matching=[k for k in self.reachable(s,j) if k!=j and s['proof'][k]['rule'] in HEAD and s['proof'][k]['formula']==r['formula']]
   if matching:
    k=min(matching);self.prunes.append({'template':name,'root_row':j,'axiom_row':k,'reason':'identical source term ID and reachable closed AX'})
    v=self.emit(name,actuals,k,depth+1,path);self.rowcache[key]=v;return v
  op=r['rule'];a=r['args']
  if op=='CALL':
   target,ats,ws=a;assert ORDER[target]<ORDER[name]
   args=tuple(self.evaluate(t,env) for t in ats)
   # Actual numeric guards are checked by context(), not assumed from order
   # witness syntax or from distinct expression identities.
   v=self.emit(target,args,None,depth+1,path+((name,j,target),))
   assert self.rows[v][2]==out
  elif op=='MP':
   major,minor=a;assert 0<=major<j and 0<=minor<j
   p=self.emit(name,actuals,major,depth+1,path);q=self.emit(name,actuals,minor,depth+1,path)
   assert self.rows[p][2]==self.I(self.rows[q][2],out)
   v=self.append([1,0,out,p,q,0,0,0,0,0,0,0],where)
  elif op=='GEN':
   label,prior=a;assert 0<=prior<j
   p=self.emit(name,actuals,prior,depth+1,path);g=self.evaluate(label,env)
   assert out==self.I(self.rows[p][2],g)+2
   v=self.append([2,0,out,p,0,g,0,0,0,0,0,0],where)
  else:
   assert op in HEAD
   ats=a[:4] if op=='R8' else a;args=[self.evaluate(t,env) for t in ats];args+= [0]*(4-len(args))
   assert out==self.packed.ax_formula(HEAD[op],args)
   v=self.append([0,HEAD[op],out,0,0,0,*args,0,0],where)
  self.rowcache[key]=v;return v
 def finish(self,root):
  # Prune again: conclusion sharing can make rows emitted earlier obsolete.
  needed=set();todo=[root]
  while todo:
   i=todo.pop()
   if i in needed:continue
   needed.add(i);r=self.rows[i]
   if r[0]==1:todo.extend(r[3:5])
   elif r[0]==2:todo.append(r[3])
  order=sorted(needed);m={old:new for new,old in enumerate(order)};rs=[];prov=[]
  for old in order:
   r=self.rows[old][:]
   if r[0]in(1,2):r[3]=m[r[3]]
   if r[0]==1:r[4]=m[r[4]]
   rs.append(r);prov.append(self.provenance[old])
  assert all(self.packed.row_valid(rs,i) for i in range(len(rs)))
  width=max(4,len(rs).bit_length(),*(v.bit_length() for r in rs for v in r))
  if width*(4+12*len(rs))>LIMITS['packet_bits']:raise Limit('packet_bits',required=width*(4+12*len(rs)))
  X,width=self.packed.pack(rs,width=width,roots=(m[root],len(rs)))
  assert self.packed.unpack(X,width)[0]==rs and self.packed.check(X,width)==[rs[m[root]][2]]
  return rs,prov,X,width,m[root]
 def stats(self):return {'emitted_before_final_pruning':len(self.rows),'contexts':len(self.contexts),'attempted_contexts':self.next_context,'evaluations':self.evaluations,'unique_value_bits':self.value_bits,'maximum_value_bits':max((max(1,v.bit_length()) for v in self.values),default=0),'reuse_counts':dict(self.reuses),'equal_conclusion_axiom_prunes':self.prunes,'erased_aliases':self.aliases,'elapsed_seconds':time.monotonic()-self.started}

# Run test_emit_native_q218_r00_v1.py for bounded representative emissions.
