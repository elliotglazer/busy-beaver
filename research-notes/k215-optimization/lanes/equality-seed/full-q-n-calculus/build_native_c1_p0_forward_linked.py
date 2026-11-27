"""Exact C1 P0: eleven finite child derivations and ten native conjunction maps."""
from pathlib import Path
from functools import lru_cache
from datetime import datetime,timezone
import ast,copy,hashlib,json,time
ROOT=Path(r'C:\Users\glaze\Documents\Codex\2026-11-12\k215-optimization');H=ROOT/'lanes/equality-seed/full-q-n-calculus'
START=time.monotonic()
seed=H/'review_c1_common_p0_gamma4.py';SEEDPIN='69050a397b99bd716fdfb623d2e8f05ea1a9e3f32641968740c9a0a79811b782'
assert hashlib.sha256(seed.read_bytes()).hexdigest()==SEEDPIN
# Reuse the independent source parser/intake only, not any proof or review verdict.
exec(compile(seed.read_text(encoding='utf-8-sig').split('# Independent eleven-clause map')[0],str(seed),'exec'),globals())
MANIFESTPIN='19bedf7837dee06669142982a5fa8cce25c0a91c18d77991a549cbfb502aa9a9'
manifest=load('c1-forward-p0-input-manifest.json',MANIFESTPIN,H)
assert manifest['source']=={'C1_witness':PINS['w1'],'full_X0':PINS['source'],'paid_P_outer':PINS['outer'],'intake':PINS['intake']}
assert manifest['whole_substitution']==[17,29] and manifest['capture']=={'Gamma_index':5,'bound_label':29,'fresh_label':101}
# C1, not C2, supplies the original7385. Actual complete witness and canonical
# P occurrences were recovered through their full existential/wrapper paths.
assert im1(7385)!=im2(7385) and computed==oldp0==imo(9149) and newp0==ims(7073)
assert capture==[(29,101,17,29)] and substitute(computed,21,30)[0]==computed
assert fv(oldp0)==fv(newp0)=={1,29}
def suffixes(a):
 rest=[a]
 for _ in range(10):_,a=both(a);rest.append(a)
 return rest
oldrests,newrests=suffixes(oldp0),suffixes(newp0)
reader=H/'review_native_r00_erasure.py';READERPIN='92919e8e1571540dcc260f45f77c9b74a5223fd472f72a2ea059bcb53d4b7b35';assert hashlib.sha256(reader.read_bytes()).hexdigest()==READERPIN
body=[]
for st in ast.parse(reader.read_text()).body:
 if isinstance(st,ast.Assign) and isinstance(st.targets[0],ast.Tuple):break
 body.append(st)
env={'__file__':str(reader)};exec(compile(ast.Module(body=body,type_ignores=[]),str(reader),'exec'),env);replay=env['ns']['replay']
cache={};native_checks=[]
def get_native(pin,path=None):
 if pin in cache:return cache[pin]
 assert time.monotonic()-START<25
 rel=path or manifest['native_parent_paths'][pin];p=ROOT/rel
 c=load(p.name,pin,p.parent)
 assert not any(r['rule'] in ('HYP','SUBST','ALPHA','CODE_ALIAS_R00') for sc in c['templates'] for r in sc['proof'])
 verified,_,_,_=replay(c);cache[pin]=(c,verified)
 native_checks.append({'sha256':pin,'path':rel,'templates':len(verified)})
 return c,verified

def native_formula(pin,name,args):
 c,verified=get_native(pin);sc=verified[name]
 assert len(args)==len(sc['parameters']) and not sc['guards'];bindings=dict(zip(sc['parameters'],args))
 @lru_cache(None)
 def go(j):
  if j in bindings:return bindings[j]
  z=c['terms'][j]
  if z[0]=='NUM':return node(*z)
  assert z[0] in ('I','Q','R','E') and all(type(k)is int and 0<=k<j for k in z[1:])
  return node(z[0],go(z[1]),go(z[2]))
 for x,y in sc['disequalities']:
  a,b=T[go(x)],T[go(y)];assert a[0]==b[0]=='NUM' and a[1]!=b[1]
 return go(sc['output'])
def canon(ts):
 result=[];unique=set()
 for j,z in enumerate(ts):
  assert tuple(z) not in unique;unique.add(tuple(z))
  if z[0]=='NUM':assert len(z)==2 and type(z[1])is int and z[1]>=0;r=node(*z)
  else:assert z[0] in ('I','Q','R','E') and len(z)==3 and all(type(k)is int and 0<=k<j for k in z[1:]);r=node(z[0],result[z[1]],result[z[2]])
  result.append(r)
 return result

def linked_check(c,expected):
 pm=canon(c['terms']);done=[]
 assert all(pin in manifest['native_parent_paths'] for pin in c['parent_pins'].values())
 for j,r in enumerate(c['proof']):
  assert time.monotonic()-START<25;k=r['rule'];args=r['args']
  if k=='CALL':f=native_formula(c['parent_pins'][r['parent']],r['export'],[pm[x] for x in args])
  elif k=='MP':
   assert len(args)==2 and all(type(v)is int and 0<=v<j for v in args);a,b=arrow(done[args[0]]);assert a==done[args[1]];f=b
  else:
   assert k=='GEN' and len(args)==2;z,p=args;assert type(p)is int and 0<=p<j and T[pm[z]][0]=='NUM';f=node('Q',pm[z],done[p])
  assert f==pm[r['formula']];done.append(f)
 assert c['endpoint']==len(done)-1 and done[-1]==pm[c['output']]==expected
 return done[-1]
checked={};child_checks=[];children={}
for item in manifest['clauses']:
 k=item['index'];assert k==len(checked) and item['old_aligned_id']==old_ids[k] and item['canonical_id']==new_ids[k]
 expected=I(old[k],new[k]);p=ROOT/item['path'];pin=item['sha256']
 if item['native_export'] is None:
  c=load(p.name,pin,p.parent);children[k]=c
  for parent in c['parent_pins'].values():get_native(parent)
  checked[k]=linked_check(c,expected);child_checks.append({'index':k,'certificate_sha256':pin,'linked_rows':len(c['proof'])})
 else:
  c,v=get_native(pin,item['path']);children[k]=c;checked[k]=native_formula(pin,item['native_export'],[]);assert checked[k]==expected
  child_checks.append({'index':k,'certificate_sha256':pin,'native_templates':len(v),'export':item['native_export']})
OPSPIN=manifest['ops_sha256'];get_native(OPSPIN)
rows=[]
def call(name,args):
 f=native_formula(OPSPIN,name,args);rows.append({'rule':'CALL','parent':'ops','export':name,'args':list(args),'formula':f});return len(rows)-1
def mp(a,b):
 x,y=arrow(rows[a]['formula']);assert x==rows[b]['formula'];rows.append({'rule':'MP','args':[a,b],'formula':y});return len(rows)-1
def imap(a,ap,b,bp,p,q):return mp(mp(call('gamma0ImplicationCongruence',[a,ap,b,bp]),p),q)
idF=call('gamma0Identity',[F]);proofs=[]
for k in range(11):
 rows.append({'rule':'IMPORT_CHECKED_GAMMA','index':k,'formula':checked[k]});proofs.append(len(rows)-1)
last=proofs[10];steps=[]
for k in reversed(range(10)):
 a,ap=old[k],new[k];b,bp=oldrests[k+1],newrests[k+1]
 nq=imap(bp,b,F,F,last,idF)
 mid=imap(ap,a,I(bp,F),I(b,F),proofs[k],nq)
 last=imap(I(a,I(b,F)),I(ap,I(bp,F)),F,F,mid,idF)
 assert rows[last]['formula']==I(oldrests[k],newrests[k]);steps.append({'index':k,'row':last,'old_suffix':oldrests[k],'canonical_suffix':newrests[k]})
output=I(oldp0,newp0);assert rows[last]['formula']==output and len(rows)==102
# Compact only terms actually reachable from finite rows, arguments and endpoints.
terms=[];pool={}
@lru_cache(None)
def put(j):
 z=T[j];key=tuple(z) if z[0]=='NUM' else (z[0],put(z[1]),put(z[2]))
 if key not in pool:assert len(terms)<50000;pool[key]=len(terms);terms.append(list(key))
 return pool[key]
serialized=[]
for r in rows:
 z=copy.deepcopy(r);z['formula']=put(r['formula'])
 if r['rule']=='CALL':z['args']=[put(a) for a in r['args']]
 serialized.append(z)
defs={'C1AlignedP0':put(oldp0),'CanonicalC1P0':put(newp0),'old_clauses':[put(a) for a in old],'canonical_clauses':[put(a) for a in new]}
ss=[{**z,'old_suffix':put(z['old_suffix']),'canonical_suffix':put(z['canonical_suffix'])} for z in steps]
pins={'gamma'+str(z['index']):{'path':z['path'],'certificate_sha256':z['sha256'],'native_export':z['native_export']} for z in manifest['clauses']};pins['ops']={'certificate_sha256':OPSPIN}
cert={'format':'c1-forward-p0-eleven-conjunct-linked-v1','terms':terms,'parent_pins':pins,'proof':serialized,'endpoint':last,'output':put(output),'definitions':defs,'conjunction_steps':ss,'source_pins':manifest['source'],'source_terms':manifest['source_terms'],'whole_substitution':[17,29],'capture':manifest['capture'],'input_manifest_sha256':MANIFESTPIN,'meaning':'Exact C1 aligned whole P0_9149, the entire capture-safe S(C1 witness P0_7385,17,29), implies canonical P0_7073. Eleven actual finite child derivations replayed, followed by ten native conjunction maps preserving right association. IMPORT_CHECKED_GAMMA abbreviates checked finite derivations and adds no axiom/rule. Gamma5 bound29-to101 retained. No wholeP/U/X0, numerical bound or kernel claim.'}
def check(c):
 assert c['parent_pins']==pins and c['source_pins']==manifest['source'] and c['source_terms']==manifest['source_terms'] and c['input_manifest_sha256']==MANIFESTPIN
 assert c['whole_substitution']==[17,29] and c['capture']==manifest['capture'] and c['definitions']==defs and c['conjunction_steps']==ss
 pm=canon(c['terms']);done=[];imports=[]
 for j,r in enumerate(c['proof']):
  if r['rule']=='IMPORT_CHECKED_GAMMA':
   k=r['index'];assert type(k)is int and 0<=k<11;f=checked[k];imports.append(k)
  elif r['rule']=='CALL':
   assert r['parent']=='ops';f=native_formula(OPSPIN,r['export'],[pm[a] for a in r['args']])
  else:
   assert r['rule']=='MP';a,b=r['args'];assert type(a)is type(b)is int and 0<=a<j and 0<=b<j;x,y=arrow(done[a]);assert x==done[b];f=y
  assert f==pm[r['formula']];done.append(f)
 assert imports==list(range(11)) and c['endpoint']==len(done)-1 and done[-1]==pm[c['output']]==output
check(cert);negative=[]
def bad(name,edit):
 c=copy.deepcopy(cert);edit(c)
 try:check(c)
 except(AssertionError,KeyError,IndexError,TypeError,ValueError):negative.append(name)
 else:raise AssertionError(('accepted corruption',name))
bad('unchecked child',lambda c:c['proof'][1].__setitem__('index',11))
bad('Gamma10 replaced by Gamma9',lambda c:c['proof'][11].__setitem__('index',9))
bad('invented axiom',lambda c:c['proof'][1].__setitem__('rule','AXIOM'))
bad('forged child hash',lambda c:c['parent_pins']['gamma10'].__setitem__('certificate_sha256','0'*64))
bad('missing Gamma5',lambda c:c['proof'].pop(6))
bad('wrong C2 witness7385',lambda c:c['source_pins'].__setitem__('C1_witness',PINS['w2']))
bad('shallow C2 P0 substituted',lambda c:c['source_terms'].__setitem__('canonical_C1_P0',11484))
bad('output PT P0 substituted',lambda c:c['source_terms'].__setitem__('canonical_C1_P0',13158))
bad('wrong free substitution label',lambda c:c['whole_substitution'].__setitem__(1,28))
bad('Gamma5 capture discarded',lambda c:c['capture'].__setitem__('fresh_label',29))
bad('capture assigned to Gamma10',lambda c:c['capture'].__setitem__('Gamma_index',10))
bad('whole P claimed',lambda c:c.__setitem__('output',defs['CanonicalC1P0']))
bad('wrong final endpoint',lambda c:c.__setitem__('output',defs['C1AlignedP0']))
mi=next(j for j,r in enumerate(serialized) if r['rule']=='MP')
bad('MP forward reference',lambda c:c['proof'][mi]['args'].__setitem__(0,len(serialized)))
bad('final MP wrong premise',lambda c:c['proof'][-1]['args'].__setitem__(1,1))
bad('wrong conjunction association',lambda c:c['conjunction_steps'].reverse())
for k in(5,10):
 c=copy.deepcopy(children[k]);c['proof'][-1]['args'][1]=0
 try:linked_check(c,I(old[k],new[k]))
 except(AssertionError,KeyError,IndexError,TypeError,ValueError):negative.append('malformed actual child '+str(k))
 else:raise AssertionError('malformed child accepted')
assert len(native_checks)==len(cache)==29
raw=(json.dumps(cert,separators=(',',':'))+'\n').encode();assert len(raw)<3*1048576 and time.monotonic()-START<25
p=H/'native-c1-p0-forward-linked-certificate.json';assert not p.exists();p.write_bytes(raw)
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'C1_P0_COMPLETE_FORWARD_FINITE_REPLAY_PASS_PENDING_INDEPENDENT_REVIEW','certificate_sha256':hashlib.sha256(raw).hexdigest(),'input_manifest_sha256':MANIFESTPIN,'bytes':len(raw),'terms':len(terms),'rows':len(serialized),'conjunction_maps':10,'actual_child_checks':child_checks,'unique_native_parent_checks':native_checks,'unique_native_parents':len(cache),'negative_controls':negative,'seconds':time.monotonic()-START,'source_parser_sha256':SEEDPIN,'native_reader_sha256':READERPIN,'generator_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'scope':cert['meaning']}
p=H/'native-c1-p0-forward-linked-generation.json';assert not p.exists();p.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report))
