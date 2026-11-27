"""Bounded root-reachable numeric emission from the accepted94 native certificate.
No proof-tree expansion. All final rows use the exact12-field primitive format.
"""
from pathlib import Path
from datetime import datetime,timezone
from collections import Counter
import hashlib,json,importlib.util
H=Path(__file__).resolve().parent;ROOT=H.parents[2]
SOURCE=ROOT/'lanes/k-schema/viable-alternative/native-positive-recursive-example.json'
PIN='e398e92f09116b6b99b437c531b55e8da7d73e03069a02a4182c89648f878fb4'
raw=SOURCE.read_bytes();assert hashlib.sha256(raw).hexdigest()==PIN
CERT=json.loads(raw);TERMS=CERT['terms'];SC={s['name']:s for s in CERT['templates']};ORDER={s['name']:i for i,s in enumerate(CERT['templates'])}
assert all(r['rule'] in {'CALL','MP','GEN','R8','H1','H2','H3','H4','H5','H6','SYM','GATE'} for s in SC.values() for r in s['proof'])
p=H/'packed-native-proof-bounded.py';assert hashlib.sha256(p.read_bytes()).hexdigest()=='0ce79792750944a13ca292667bb912b4f31239b4fd0704a24f14ccd3959db81f'
sp=importlib.util.spec_from_file_location('packed',p);packed=importlib.util.module_from_spec(sp);sp.loader.exec_module(packed)
LIMITS={'rows':128,'numeral_bits':65536,'unique_value_bits':8*1024*1024,'evaluations':10000,'contexts':2048,'proof_depth':160,'packet_bits':1<<21}
HEAD={**{'H'+str(i):i for i in range(1,7)},'SYM':7,'GATE':8,'R8':9}

class Limit(Exception):
 def __init__(self,kind,**info):self.info={'kind':kind,**info};super().__init__(str(self.info))

class Emitter:
 def __init__(self):
  self.rows=[];self.provenance=[];self.values={};self.value_bits=0;self.evalcache={};self.contexts={};self.rowcache={};self.conclusions={};self.reuses=Counter();self.prunes=[];self.last_location=None;self.evaluations=0
  packed.I=self.I # Same exact polynomial, with tighter pre-multiplication caps.
 def remember(self,v):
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
   if len(self.contexts)>=LIMITS['contexts']:raise Limit('contexts')
   for x in actuals:self.remember(x)
   ctx=len(self.contexts);self.contexts[key]=(ctx,dict(zip(par,actuals)))
   for a,b in SC[name]['guards']:assert self.evaluate(a,(ctx,self.contexts[key][1]))<=self.evaluate(b,(ctx,self.contexts[key][1]))
   for a,b in SC[name].get('disequalities',[]):assert self.evaluate(a,(ctx,self.contexts[key][1]))!=self.evaluate(b,(ctx,self.contexts[key][1]))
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
  return out
 def append(self,row,where):
  for v in row:self.remember(v)
  f=row[2]
  if f in self.conclusions:self.reuses['numeric_conclusion_after_dependencies']+=1;return self.conclusions[f]
  if len(self.rows)>=LIMITS['rows']:raise Limit('rows')
  i=len(self.rows);self.rows.append(row)
  assert packed.row_valid(self.rows,i),('invalid primitive row',where)
  self.provenance.append(where);self.conclusions[f]=i;return i
 def emit(self,name,actuals=(),row=None,depth=0,path=()):
  if depth>LIMITS['proof_depth']:raise Limit('proof_depth')
  env=self.context(name,actuals);s=SC[name];j=s['endpoint'] if row is None else row
  assert 0<=j<len(s['proof']);key=(env[0],j)
  if key in self.rowcache:self.reuses['same_source_instance']+=1;return self.rowcache[key]
  self.last_location={'template':name,'row':j};r=s['proof'][j];out=self.evaluate(r['formula'],env)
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
   assert out==packed.ax_formula(HEAD[op],args)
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
  assert all(packed.row_valid(rs,i) for i in range(len(rs)))
  width=max(4,len(rs).bit_length(),*(v.bit_length() for r in rs for v in r))
  if width*(4+12*len(rs))>LIMITS['packet_bits']:raise Limit('packet_bits',required=width*(4+12*len(rs)))
  X,width=packed.pack(rs,width=width,roots=(m[root],len(rs)))
  assert packed.unpack(X,width)[0]==rs and packed.check(X,width)==[rs[m[root]][2]]
  return rs,prov,X,width,m[root]
 def stats(self):return {'emitted_before_final_pruning':len(self.rows),'contexts':len(self.contexts),'evaluations':self.evaluations,'unique_value_bits':self.value_bits,'maximum_value_bits':max((max(1,v.bit_length()) for v in self.values),default=0),'reuse_counts':dict(self.reuses),'equal_conclusion_axiom_prunes':self.prunes}

def main():
 jobs=[('step3_MP','step3',(1,2,3,0,1),None),('actual_capture_atomic_reverse','rAtomSecondReverse',(2,3,1),None),('library_truth_GEN_node','truthAliasVacuity',(1,),4),('full_capture_forward_attempt','positiveCaptureAlphaForward',(),None)]
 reports=[]
 for label,name,args,row in jobs:
  e=Emitter();item={'case':label,'template':name,'actuals':list(args),'selected_source_row':row,'limit_policy':LIMITS}
  try:
   root=e.emit(name,args,row);rs,prov,X,width,root=e.finish(root)
   payload={'width':width,'roots':[root,len(rs)],'field_order':['tag','head','conclusion','p','q','g','a','b','c','u','reserved0','reserved1'],'rows_hex':[[hex(v) for v in r] for r in rs],'provenance':prov}
   text=(json.dumps(payload,indent=2)+'\n').encode();assert len(text)<1024*1024
   dest=H/('emitted-interned-'+label+'.json');assert not dest.exists();dest.write_bytes(text)
   packet=X.to_bytes((X.bit_length()+7)//8,'little');dst=H/('emitted-interned-'+label+'.bin');assert not dst.exists();dst.write_bytes(packet)
   item.update(status='EMITTED_AND_PRIMITIVE_CHECKED',rows=len(rs),width=width,packet_bits=X.bit_length(),row_file=dest.name,row_sha256=hashlib.sha256(text).hexdigest(),packet_file=dst.name,packet_sha256=hashlib.sha256(packet).hexdigest(),root_conclusion_hex=hex(rs[root][2]))
  except Limit as ex:item.update(status='STOPPED_AT_EXPLICIT_RESOURCE_CAP',limit=ex.info)
  item['stats']=e.stats();reports.append(item)
 report={'utc':datetime.now(timezone.utc).isoformat(),'source_sha256':PIN,'emitter_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'packed_checker_sha256':'0ce79792750944a13ca292667bb912b4f31239b4fd0704a24f14ccd3959db81f','cases':reports,'scope':'Actual bounded numeric primitive row emission from selected nodes/instances of the accepted94 library. Full capture is only claimed if its case succeeds. No all-input generator theorem.'}
 p=H/'bounded-native-emission-interned-results.json';assert not p.exists();raw=(json.dumps(report,indent=2)+'\n').encode();assert len(raw)<1024*1024;p.write_bytes(raw)
 print(json.dumps({'report_sha256':hashlib.sha256(raw).hexdigest(),'cases':[{k:v for k,v in r.items() if k not in ['root_conclusion_hex','stats','limit_policy']} for r in reports]},indent=2))

if __name__=='__main__':main()