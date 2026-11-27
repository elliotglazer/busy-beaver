"""Small capped integration checks; writes only versioned local evidence."""
from pathlib import Path
from datetime import datetime,timezone
import ast,copy,hashlib,importlib.util,json
H=Path(__file__).resolve().parent;ROOT=H.parents[2];M=ROOT/'lanes/logical-basis/bb195-metatheory'
def module(path,name):
 spec=importlib.util.spec_from_file_location(name,path);m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m);return m
e=module(H/'emit-native-q218-r00-v1.py','emitter218')
new=e.load_packed();old=module(M/'packed-native-proof-bounded.py','original219')
# Only GATE's formula changes. All other validator/codec functions stay exact.
def fns(p):return {n.name:ast.dump(n,include_attributes=False) for n in ast.parse(p.read_text()).body if isinstance(n,ast.FunctionDef)}
f0=fns(M/'packed-native-proof-bounded.py');f1=fns(e.PACKED_PATH)
assert f0.keys()==f1.keys()
assert [n for n in f0 if f0[n]!=f1[n]]==['GATE','main']
for n in f0:
 if n not in ('GATE','main'):assert f0[n]==f1[n]
# Match GATE's canonical symbolic AST to actual source audit before numerical samples.
audit=json.loads((H/'q218-logical-delta-audit.json').read_text())
assert audit['sources']['218']['source_sha256']==e.CERT['source_pin']
I=lambda a,b:['I',a,b];Q=lambda a,b:['Q',a,b];R=lambda a,b:['R',a,b];E=lambda a,b:['E',a,b]
N=lambda a:I(a,'F');And=lambda a,b:N(I(a,N(b)));Ex=lambda x,a:N(Q(x,N(a)))
a,b,c='a','b','c';z=E(a,b);u=R(a,b);X=R(z,u);Y=I(R(a,u),E(u,b))
G=N(I(Ex(z,Q(u,And(I(Y,X),I(X,Y)))),I(I(E(a,b),Q(c,E(a,b))),N(I(R(a,b),Q(c,R(a,b)))))))
assert audit['sources']['218']['forms'][1]==G
def evalgate(t,env):
 if isinstance(t,str):return 1 if t=='F' else env[t]
 return {'I':new.I,'Q':new.Q,'R':new.R,'E':new.E}[t[0]](evalgate(t[1],env),evalgate(t[2],env))
for a,b,c in [(0,0,1),(0,1,2),(1,0,2)]:assert new.GATE(a,b,c)==evalgate(G,{'a':a,'b':b,'c':c})

reports=[];saved={}
jobs=[('mp','step3',(1,2,3,0,1),None),('gen','truthAliasVacuity',(1,),4),('gate218','oldGateFromQ218',(0,0,1),0),('r00_erasure','nativeZeroIrreflexivityCodeIdentity',(),None),('full_as_empty_capped','asDomainEmptyAxiom',(1,2,3,4),None)]
for label,name,args,row in jobs:
 em=e.Emitter();item={'case':label,'template':name,'actuals':list(args),'source_row':row,'limits':dict(e.LIMITS)}
 try:
  if label=='r00_erasure':
   prior=em.emit(name,args,2);before=len(em.rows);idx=em.emit(name,args,row)
   assert idx==prior and len(em.rows)==before and len(em.aliases)==1
   item['alias_adds_zero_rows_and_reuses_prior']=True
  else:idx=em.emit(name,args,row)
  rs,prov,X,width,root=em.finish(idx)
  # Validate with an independent, unmodified-arithmetic instance, not em.packed.
  assert new.check(X,width)==[rs[root][2]]
  assert all(new.row_valid(rs,i) for i in range(len(rs)))
  assert all(r[0] in (0,1,2) for r in rs)
  env=em.context(name,args);j=e.SC[name]['endpoint'] if row is None else row
  assert rs[root][2]==em.evaluate(e.SC[name]['proof'][j]['formula'],env)
  payload={'source_certificate_sha256':e.PIN,'source_pin':e.CERT['source_pin'],'width':width,'roots':[root,len(rs)],'rows_hex':[[hex(v) for v in r] for r in rs],'provenance':prov,'erased_aliases_before_final_pruning':em.aliases}
  raw=(json.dumps(payload,indent=2)+'\n').encode();assert len(raw)<1<<20
  dest=H/f'q218-r00-v1-emitted-{label}.json';assert not dest.exists();dest.write_bytes(raw)
  packet=X.to_bytes((X.bit_length()+7)//8,'little');assert len(packet)<1<<20
  out=H/f'q218-r00-v1-emitted-{label}.bin';assert not out.exists();out.write_bytes(packet)
  item.update(status='EMITTED_AND_VALID218_CHECKED',rows=len(rs),width=width,packet_bits=X.bit_length(),row_file=dest.name,row_sha256=hashlib.sha256(raw).hexdigest(),packet_file=out.name,packet_sha256=hashlib.sha256(packet).hexdigest(),root_conclusion_bits=rs[root][2].bit_length())
  saved[label]=(rs,X,width,root)
 except e.Limit as ex:item.update(status='STOPPED_AT_EXPLICIT_RESOURCE_CAP',limit=ex.info)
 item['stats']=em.stats();reports.append(item)
assert len(saved)==4
assert saved['r00_erasure'][0][saved['r00_erasure'][3]][2]==16
assert reports[-1]['status']=='STOPPED_AT_EXPLICIT_RESOURCE_CAP'

negative=[]
def reject(label,fn):
 try:fn()
 except (AssertionError,ValueError,IndexError,KeyError):negative.append(label)
 else:raise AssertionError(('invalid control accepted',label))
def rowreject(label,rs):
 X,w=new.pack(rs);assert new.check(X,w) is None;negative.append(label)
rs=[new.ax(8,0,0,1)];rs[0][2]=old.GATE(0,0,1);rowreject('old_G219_as_native_head8',rs)
assert old.check(saved['gate218'][1],saved['gate218'][2]) is None
rs=[new.ax(8,0,0,1)];rs[0][8]=0;rowreject('failed_GATE_freshness',rs)
rs=[new.ax(9,0,0,0,0)];rs[0][9]=1;rowreject('failed_rho_dominance',rs)
rs=[new.ax(9,0,0,0,0)];rs[0][0]=3;rowreject('alias_as_primitive_tag',rs)
rs=copy.deepcopy(saved['gen'][0]);idx=next(i for i,r in enumerate(rs) if r[0]==2);rs[idx][3]=idx;rowreject('forward_GEN',rs)
rs=copy.deepcopy(saved['mp'][0]);idx=next(i for i,r in enumerate(rs) if r[0]==1);rs[idx][2]+=1;rowreject('wrong_MP_conclusion',rs)
rs=copy.deepcopy(saved['r00_erasure'][0]);rs[0][10]=1;rowreject('nonzero_reserved_field',rs)
X,w=saved['mp'][1:3];assert new.check(X+(1<<w),w) is None;negative.append('wrong_width_header')

def mini(terms,prior,out,args=[0]):
 return {'terms':terms,'templates':[{'name':'mini','proof':[{'rule':'unused','formula':prior},{'rule':'CODE_ALIAS_R00','args':args,'formula':out}]}]}
for label,terms,prior,out in [
 ('I00_not_R00_alias',[['NUM',0],['I',0,0]],0,1),
 ('nonzero_diagonal_not_alias',[['NUM',1],['R',0,0]],0,1),
 ('parameter_diagonal_not_alias',[['NUM',1],['VAR','m','a'],['R',1,1]],0,2),
 ('wrong_false_code',[['NUM',0],['NUM',1],['R',0,0]],0,2)]:
 reject(label,lambda terms=terms,prior=prior,out=out:e.validate_alias(mini(terms,prior,out),'mini',1))
for bad in [-1,1,2,True]:reject('bad_alias_index_'+str(bad),lambda bad=bad:e.validate_alias(mini([['NUM',0],['NUM',1],['R',0,0]],1,2,[bad]),'mini',1))
# A repeated failed context may not become a cached accepted one.
em=e.Emitter()
for i in range(2):reject('failed_guard_not_cached_'+str(i),lambda:em.emit('oldGateFromQ218',(0,0,0),0))
assert not em.contexts

caps=[]
def cap(label,key,value,action):
 previous=e.LIMITS[key];e.LIMITS[key]=value
 try:
  em=e.Emitter()
  try:action(em)
  except e.Limit as ex:caps.append({'case':label,'kind':ex.info['kind']})
  else:raise AssertionError(('cap missed',label))
 finally:e.LIMITS[key]=previous
cap('zero_row_budget','rows',0,lambda em:em.emit('oldGateFromQ218',(0,0,1),0))
cap('zero_time_budget','seconds',0,lambda em:em.remember(1))
cap('small_numeral_budget','numeral_bits',16,lambda em:em.emit('oldGateFromQ218',(0,0,1),0))
cap('zero_context_budget','contexts',0,lambda em:em.emit('step3',(1,2,3,0,1)))
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'BOUNDED_Q218_R00_EMITTER_INTEGRATION_PASS','source_certificate_sha256':e.PIN,'source_pin':e.CERT['source_pin'],'emitter_sha256':hashlib.sha256((H/'emit-native-q218-r00-v1.py').read_bytes()).hexdigest(),'validator_sha256':e.PACKED_PIN,'test_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'unchanged_validator_functions':[n for n in f0 if n not in ('GATE','main')],'exact_GATE_source_AST_and_numeric_cases':3,'cases':reports,'negative_controls':negative,'resource_cap_controls':caps,'scope':'Four actual small numeric proof packets. Alias emits no primitive row. Full AS-empty stops at cap; no full-Q or kernel claim.'}
out=H/'q218-r00-v1-emitter-results.json';assert not out.exists();out.write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({'status':report['status'],'cases':[{k:v for k,v in r.items() if k in ('case','status','rows','width','packet_bits','limit','alias_adds_zero_rows_and_reuses_prior')} for r in reports],'negative_count':len(negative),'cap_controls':caps,'report_sha256':hashlib.sha256(out.read_bytes()).hexdigest()},indent=2))
