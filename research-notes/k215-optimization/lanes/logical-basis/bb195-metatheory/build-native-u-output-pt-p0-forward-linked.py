"""Exact forward output-PT P0 assembly, gated by independent child acceptance."""
from pathlib import Path
from functools import lru_cache
from collections import Counter
from datetime import datetime,timezone
import ast,copy,json,hashlib,time
H=Path(__file__).resolve().parent;seed=H/'check-gamma0-shared-app-independent.py'
assert hashlib.sha256(seed.read_bytes()).hexdigest()=='1f7f211d29bdc9971e1f078cfb54e0f85a45f2db488cda7c979299d642bc8b38'
body=[]
for st in ast.parse(seed.read_text(encoding='utf-8-sig')).body:
 if isinstance(st,ast.Assign)and any(isinstance(t,ast.Name)and t.id=='a'for t in st.targets):break
 body.append(st)
exec(compile(ast.Module(body=body,type_ignores=[]),str(seed),'exec'),globals())
QDIR=W/'lanes/q-machine/viable-alternative'
MANIFEST_PIN='18f73dea0b77040a493975cbd65bfe4da887532d19ec3680bc35e196d3e82866'
manifest=load(H/'forward-pt-p0-input-manifest.json',MANIFEST_PIN)
# Administrative review gates are checked before proof replay. They supply no theorem.
gp=H/'forward-pt-p0-independent-gates.json';assert gp.exists(),'Independent review gates are not yet complete'
gates=json.loads(gp.read_bytes());assert gates['status']=='ALL_FINAL_CLAUSE_SOURCE_REVIEWS_PASS'and gates['unresolved']==[]
for k in(8,9,10):
 gate=gates['clauses'][str(k)];assert gate['accepted']is True and gate['certificate_sha256']==manifest['clauses'][k]['sha256']
 for x in gate['evidence']:assert hashlib.sha256((W/x['path']).read_bytes()).hexdigest()==x['sha256']
GATEPIN=hashlib.sha256(gp.read_bytes()).hexdigest()
# Recover the genuine U antecedent P(S), keeping output P(T) distinct.
j=sm[S['roots']['X0Constant_X17']]
for z in(19,20,21):_,j=allguard(j,z)
for _ in range(5):_,j=imp(j)
_,j=conj(exists(j,22));_,j=conj(exists(j,23));_,j=conj(j);_,j=conj(j);nu,_=conj(j);assert nu==sm[13199]
sc0=next(s for s in O['templates']if s['name']=='c2Coordinates_emptySourceHasTypedUConstantMapWitnessFixed')
_,j=imp(om[sc0['output']]);_,j=conj(exists(j,22));payload,_=conj(exists(j,23));_,j=conj(payload);_,j=conj(j);_,j=conj(j);ou,_=conj(j);assert ou==om[18676]
def uparts(j,ls):
 _,j=allguard(j,ls[0]);_,j=allguard(j,ls[1]);_,j=imp(j);ps,ex=imp(j)
 _,j=conj(exists(ex,ls[2]));_,j=conj(exists(j,ls[3]));_,j=conj(j);pt,_=conj(j);return ps,pt
nps,npt=uparts(nu,(24,25,26,27));ops,opt=uparts(ou,(40,41,42,43));assert(nps,npt,ops)==(sm[12236],sm[13164],om[7436])
def pparts(j,x,y):
 _,j=allguard(j,x);_,j=allguard(j,y);_,j=imp(j);_,p0=imp(j);gs=[];j=p0
 for _ in range(10):a,j=conj(j);gs.append(a)
 gs.append(j);return p0,gs
np0,ng=pparts(nps,26,27);op0,og=pparts(ops,17,20);tp0,tg=pparts(npt,28,29)
assert np0==sm[12230]and op0==om[7385]and tp0==sm[13158]
# Reuse independently authored syntax functions, not any producer setup.
f=H/'check-u-ps-gamma4-reverse-independent.py';assert hashlib.sha256(f.read_bytes()).hexdigest()=='1678154e71487a318452155e7aa117d89ad5be90d85845a55143323a575bc095'
captures=[]
exec(compile(ast.Module(body=[n for n in ast.parse(f.read_text(encoding='utf-8-sig')).body if isinstance(n,ast.FunctionDef)and n.name in('labs','safe')],type_ignores=[]),str(f),'exec'))
def split11(j):
 clauses=[];suffixes=[j]
 for _ in range(10):a,j=conj(j);clauses.append(a);suffixes.append(j)
 return clauses+[j],suffixes
assert pparts(opt,17,20)[0]==op0
old=safe(op0,17,28);olds,oldrests=split11(old);news,newrests=split11(tp0)
assert fv(old)==fv(tp0)=={1,28}and safe(old,20,29)==old
assert (17,28,28,101) in captures
_,g5body=allguard(olds[5],101);assert 101 in bound(olds[5])
_,g10body=allguard(olds[10],24);_,g10body=allguard(g10body,25);_,g10body=imp(g10body);_,g10body=allguard(g10body,26)
assert [next(k for k,v in enumerate(sm)if v==a)for a in news]==[12452,12484,12655,12695,12722,12756,12822,12862,12966,13072,13128]
assert [next(k for k,v in enumerate(om)if v==a)for a in og]==[6617,6649,6716,6756,6798,6875,6941,7015,7161,7244,7355]
rp=H/'check-native-library-q218.py';RP='b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750';assert hashlib.sha256(rp.read_bytes()).hexdigest()==RP
body=[]
for st in ast.parse(rp.read_text()).body:
 if isinstance(st,ast.Assign)and isinstance(st.targets[0],ast.Tuple):break
 body.append(st)
env={'__file__':str(rp)};exec(compile(ast.Module(body=body,type_ignores=[]),str(rp),'exec'),env);replay=env['ns']['replay']
native_cache={};checked_native=[]
def get_native(pin,path=None):
 if pin in native_cache:return native_cache[pin]
 assert time.monotonic()-START<25
 p=W/(path or manifest['native_parent_paths'][pin]);c=load(p,pin)
 assert not any(r['rule']=='CODE_ALIAS_R00'for t in c['templates']for r in t['proof'])
 verified,_,_,_=replay(c)
 native_cache[pin]=(c,verified);checked_native.append({'sha256':pin,'path':str(p.relative_to(W)).replace('\\','/'),'templates':len(verified)})
 return c,verified
def native_formula(pin,name,args):
 c,verified=get_native(pin);sc=verified[name]
 assert len(args)==len(sc['parameters'])and not sc['guards'];sub=dict(zip(sc['parameters'],args))
 @lru_cache(None)
 def val(j):
  if j in sub:return sub[j]
  t=c['terms'][j]
  if t[0]=='NUM':return mk(*t)
  assert t[0]in('I','Q','R','E');return mk(t[0],val(t[1]),val(t[2]))
 for x,y in sc['disequalities']:
  a,b=ct[val(x)],ct[val(y)];assert a[0]==b[0]=='NUM'and a[1]!=b[1]
 return val(sc['output'])
def linked_check(c,expected):
 pm=canon(c['terms']);out=[]
 assert all(pin in manifest['native_parent_paths']for pin in c['parent_pins'].values())
 for j,r in enumerate(c['proof']):
  assert time.monotonic()-START<25
  rule=r['rule'];args=r['args']
  if rule=='CALL':f=native_formula(c['parent_pins'][r['parent']],r['export'],[pm[k]for k in args])
  elif rule=='MP':
   assert len(args)==2 and all(type(k)is int and 0<=k<j for k in args);a,b=imp(out[args[0]]);assert a==out[args[1]];f=b
  else:
   assert rule=='GEN'and len(args)==2;z,k=args;assert type(k)is int and 0<=k<j and ct[pm[z]][0]=='NUM';f=mk('Q',pm[z],out[k])
  assert f==pm[r['formula']];out.append(f)
 assert c['endpoint']==len(out)-1 and out[-1]==pm[c['output']]==expected
 return out[-1]
checked_roots={};checks=[];children={}
for item in manifest['clauses']:
 k=item['index'];pin=item['sha256'];assert k==len(checked_roots);expected=i(olds[k],news[k])
 if item['native_export'] is None:
  c=load(W/item['path'],pin);children[k]=c
  for p in c['parent_pins'].values():get_native(p)
  checked_roots[k]=linked_check(c,expected);checks.append({'index':k,'sha256':pin,'linked_rows':len(c['proof']),'parents':len(c['parent_pins'])})
 else:
  c,verified=get_native(pin,item['path']);children[k]=c
  checked_roots[k]=native_formula(pin,item['native_export'],[]);assert checked_roots[k]==expected
  checks.append({'index':k,'sha256':pin,'native_templates':len(verified),'export':item['native_export']})
OPSPIN=manifest['ops_sha256'];get_native(OPSPIN)
rows=[]
def call(name,args):
 f=native_formula(OPSPIN,name,args);rows.append({'rule':'CALL','parent':'ops','export':name,'args':list(args),'formula':f});return len(rows)-1
def mp(a,b):
 x,y=imp(rows[a]['formula']);assert x==rows[b]['formula'];rows.append({'rule':'MP','args':[a,b],'formula':y});return len(rows)-1
def imap(a,ap,b,bp,p,q):return mp(mp(call('gamma0ImplicationCongruence',[a,ap,b,bp]),p),q)
idF=call('gamma0Identity',[F]);proofs=[]
for k in range(11):
 rows.append({'rule':'IMPORT_CHECKED_GAMMA','index':k,'formula':checked_roots[k]});proofs.append(len(rows)-1)
last=proofs[10];steps=[]
for k in reversed(range(10)):
 a,ap=olds[k],news[k];b,bp=oldrests[k+1],newrests[k+1]
 nq=imap(bp,b,F,F,last,idF)
 mid=imap(ap,a,i(bp,F),i(b,F),proofs[k],nq)
 last=imap(i(a,i(b,F)),i(ap,i(bp,F)),F,F,mid,idF)
 assert rows[last]['formula']==i(oldrests[k],newrests[k]);steps.append({'index':k,'row':last,'actual_suffix':newrests[k],'old_suffix':oldrests[k]})
output=i(old,tp0);assert rows[last]['formula']==output and len(rows)==102
# Serialize only term nodes reachable from the explicit linked rows/definitions.
terms=[];pool2={}
@lru_cache(None)
def put(j):
 t=ct[j];z=tuple(t)if t[0]=='NUM'else(t[0],put(t[1]),put(t[2]))
 if z not in pool2:assert len(terms)<50000;pool2[z]=len(terms);terms.append(list(z))
 return pool2[z]
serialized=[]
for r in rows:
 z=copy.deepcopy(r);z['formula']=put(r['formula'])
 if r['rule']=='CALL':z['args']=[put(a)for a in r['args']]
 serialized.append(z)
defs={'ActualP0':put(tp0),'OldCaptureSafeP0':put(old),'actual_clauses':[put(a)for a in news],'old_clauses':[put(a)for a in olds]}
ss=[{**z,'actual_suffix':put(z['actual_suffix']),'old_suffix':put(z['old_suffix'])}for z in steps]
pins={'gamma'+str(x['index']):{'path':x['path'],'certificate_sha256':x['sha256'],'native_export':x['native_export']}for x in manifest['clauses']};pins['ops']={'certificate_sha256':OPSPIN}
cert={'format':'forward-output-pt-p0-eleven-conjunct-linked-v1','terms':terms,'parent_pins':pins,'proof':serialized,'endpoint':last,'output':put(output),'definitions':defs,'conjunction_steps':ss,'source_pins':{'whole_witness':OP,'full_x0':SP},'source_terms':{'raw_old_p':7457,'paid_old_pt':1214,'old_p0':7385,'actual_p':13164,'actual_p0':13158},'input_manifest_sha256':MANIFEST_PIN,'independent_gate_file_sha256':GATEPIN,'meaning':'The ENTIRE capture-safe S(oldP0_7385,17,28), retaining Gamma5 fresh101, implies literal output-PT P0_13158. Eleven checked child proofs and ten paid conjunction maps. IMPORT_CHECKED_GAMMA abbreviates replayed finite derivations, not an extra logical rule. No outer P or U claim.'}
def check(c):
 assert c['parent_pins']==pins and c['source_pins']==cert['source_pins']and c['source_terms']==cert['source_terms']and c['input_manifest_sha256']==MANIFEST_PIN and c['independent_gate_file_sha256']==GATEPIN
 pm=canon(c['terms']);assert c['definitions']==defs and c['conjunction_steps']==ss;done=[];imports=[]
 for j,r in enumerate(c['proof']):
  if r['rule']=='IMPORT_CHECKED_GAMMA':
   k=r['index'];assert type(k)is int and 0<=k<11;f=checked_roots[k];imports.append(k)
  elif r['rule']=='CALL':
   assert r['parent']=='ops';f=native_formula(OPSPIN,r['export'],[pm[a]for a in r['args']])
  else:
   assert r['rule']=='MP';a,b=r['args'];assert type(a)is int and type(b)is int and 0<=a<j and 0<=b<j;x,y=imp(done[a]);assert x==done[b];f=y
  assert f==pm[r['formula']];done.append(f)
 assert imports==list(range(11))and c['endpoint']==len(done)-1 and done[-1]==pm[c['output']]==output
check(cert);negative=[]
def bad(name,edit):
 c=copy.deepcopy(cert);edit(c)
 try:check(c)
 except(AssertionError,KeyError,IndexError,TypeError,ValueError):negative.append(name)
 else:raise AssertionError(('corruption accepted',name))
bad('unverified child',lambda c:c['proof'][1].__setitem__('index',11))
bad('Gamma10 replaced by Gamma9',lambda c:c['proof'][11].__setitem__('index',9))
bad('invented axiom',lambda c:c['proof'][1].__setitem__('rule','AXIOM'))
bad('forged child hash',lambda c:c['parent_pins']['gamma10'].__setitem__('certificate_sha256','0'*64))
bad('missing Gamma10',lambda c:c['proof'].pop(11))
bad('shallow input scope',lambda c:c['source_terms'].__setitem__('actual_p0',11484))
bad('input PS scope',lambda c:c['source_terms'].__setitem__('actual_p0',12230))
bad('whole P claimed',lambda c:c.__setitem__('output',defs['ActualP0']))
bad('lost old capture substitution',lambda c:c.__setitem__('output',defs['OldCaptureSafeP0']))
bad('reversed endpoints',lambda c:c.__setitem__('output',defs['actual_clauses'][0]))
mi=next(j for j,r in enumerate(serialized)if r['rule']=='MP')
bad('MP forward reference',lambda c:c['proof'][mi]['args'].__setitem__(0,len(serialized)))
bad('final MP wrong premise',lambda c:c['proof'][-1]['args'].__setitem__(1,1))
bad('wrong association record',lambda c:c['conjunction_steps'].reverse())
# A real child-level malformed Gamma10 link is also rejected by the generic
# read-only link checker; no trusted receipt supplies child formulas.
b=copy.deepcopy(children[10]);b['proof'][-1]['args'][1]=0
try:linked_check(b,i(olds[10],news[10]))
except(AssertionError,KeyError,IndexError,TypeError,ValueError):negative.append('malformed actual Gamma10 child')
else:raise AssertionError('malformed child accepted')
raw=(json.dumps(cert,separators=(',',':'))+'\n').encode();assert len(raw)<3*1048576 and time.monotonic()-START<25
p=H/'native-u-output-pt-p0-forward-linked-certificate.json';assert not p.exists();p.write_bytes(raw)
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'FORWARD_OUTPUT_PT_P0_COMPLETE_FINITE_REPLAY_PASS_PENDING_INDEPENDENT_REVIEW','certificate_sha256':hashlib.sha256(raw).hexdigest(),'bytes':len(raw),'terms':len(terms),'rows':len(serialized),'conjunction_maps':10,'actual_child_checks':checks,'unique_native_parent_checks':checked_native,'unique_native_parents':len(checked_native),'negative_controls':negative,'seconds':time.monotonic()-START,'generator_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'scope':cert['meaning']}
p=H/'native-u-output-pt-p0-forward-linked-generation.json';assert not p.exists();p.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report))
