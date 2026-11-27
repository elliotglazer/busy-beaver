"""Whole C1 P7415 -> literal P7079, consuming exact checked P0 and four guards."""
from pathlib import Path
from functools import lru_cache
from datetime import datetime,timezone
import ast,copy,hashlib,json,time
ROOT=Path(r'C:\Users\glaze\Documents\Codex\2026-11-12\k215-optimization');H=ROOT/'lanes/equality-seed/full-q-n-calculus';S=ROOT/'lanes/k-schema/viable-alternative';START=time.monotonic()
P0PIN='b744c9a9d35923bee7956b65527300a46096715f3daa39fe20e35d29d705fd3f';P0GEN='779777fcf6961d778d0574880ff1e3f8920a33cea80b83a1a5c7392077cb710b'
p=H/'build_native_c1_p0_forward_linked.py';assert hashlib.sha256(p.read_bytes()).hexdigest()==P0GEN
# Read-only full dependency replay stops before that producer's tests or writes.
g={'__file__':str(p)};exec(compile(p.read_text().split('check(cert);negative=[]')[0],str(p),'exec'),g)
def load(p,pin):
 raw=p.read_bytes();assert len(raw)<3*1048576 and hashlib.sha256(raw).hexdigest()==pin;return json.loads(raw)
p0=load(H/'native-c1-p0-forward-linked-certificate.json',P0PIN);g['check'](p0)
T,node,native,get_native=g['T'],g['node'],g['native_formula'],g['get_native'];I=lambda a,b:node('I',a,b);N=lambda n:node('NUM',n)
parts,arrow=g['parts'],g['arrow'];oldP,newP,middle=g['oldP'],g['newP'],g['aligned'];p0old,p0new=g['oldp0'],g['newp0']
pm=g['canon'](p0['terms']);p0formula=pm[p0['output']];assert p0formula==I(p0old,p0new)
spec={
 'outer':('39b2264ae1ec5c42bb94046fc34131b0e13379e047595ed27c57508259271ebd','lanes/k-schema/viable-alternative/native-c1-whole-p-both-outer-certificate.json'),
 'well':('7c45244849ea776997d10a04c49466aad8719a2b71cade8153704afc259f368b','lanes/k-schema/viable-alternative/native-c1-p-well-guard-certificate.json'),
 'subset':('bc5ace2af1e03cb17b4434d61439c1a59c5a657980faede7476e3c927b83dd1c','lanes/k-schema/viable-alternative/native-c1-p-subset-guard-certificate.json'),
 'domains':('c4fbb57fa9b71ffa67c8c3b942244719b98b399e94402b8232c924db84950089','lanes/q-machine/viable-alternative/native-domain-probe-schema-certificate.json'),
 'ops':('6c1a1f09e6352562dd4fe34e6fc47e26871080eda845e45d440a05826a753f8a','lanes/equality-seed/full-q-n-calculus/native-gamma0-congruence-operations-certificate.json')}
for alias,(pin,path) in spec.items():get_native(pin,path)
oldparts=parts(middle,(29,30));newparts=parts(newP,(29,30));assert oldparts[-1]==p0old and newparts[-1]==p0new
assert g['fv'](oldP)==g['fv'](middle)==g['fv'](newP)=={1,27}
assert oldparts[:4]==tuple(g['imo'](i) for i in(8128,8341,23215,8733))
assert newparts[:4]==tuple(g['ims'](i) for i in(723,728,3209,6112))
leaves={};guard_exports=[('domains','domain29_toFixed'),('domains','domain30_toFixed'),('well','c1CanonicalWell29_30ToAlignedOld'),('subset','c1CanonicalSubset29_27ToAlignedOld')]
for k,(alias,name) in enumerate(guard_exports):
 f=native(spec[alias][0],name,[]);assert f==I(newparts[k],oldparts[k]);leaves[(newparts[k],oldparts[k])]=(alias,name)
assert native(spec['outer'][0],'c1WholePBothOuterBinders',[])==I(oldP,middle)
rows=[]
def call(alias,name,args=()):
 f=native(spec[alias][0],name,list(args));rows.append({'rule':'CALL','parent':alias,'export':name,'args':list(args),'formula':f});return len(rows)-1
def mp(p,q):
 a,b=arrow(rows[p]['formula']);assert a==rows[q]['formula'];rows.append({'rule':'MP','args':[p,q],'formula':b});return len(rows)-1
def gen(x,p):
 assert T[x][0]=='NUM';rows.append({'rule':'GEN','args':[x,p],'formula':node('Q',x,rows[p]['formula'])});return len(rows)-1
def compose(p,q):
 a,b=arrow(rows[p]['formula']);bb,c=arrow(rows[q]['formula']);assert b==bb;return mp(mp(call('ops','composition',(a,b,c)),p),q)
@lru_cache(None)
def prove(a,b):
 assert time.monotonic()-START<25
 if (a,b)==(p0old,p0new):rows.append({'rule':'IMPORT_CHECKED_P0','formula':p0formula});return len(rows)-1
 if (a,b) in leaves:return call(*leaves[(a,b)])
 if a==b:return call('ops','gamma0Identity',(a,))
 x,y=T[a],T[b];assert x[0]==y[0]
 if x[0]=='I':
  p,q=prove(y[1],x[1]),prove(x[2],y[2]);return mp(mp(call('ops','gamma0ImplicationCongruence',(x[1],y[1],x[2],y[2])),p),q)
 assert x[0]=='Q' and x[1]==y[1];p=prove(x[2],y[2]);r=gen(x[1],p);return mp(call('ops','distribution',(x[2],y[2],x[1])),r)
first=call('outer','c1WholePBothOuterBinders');last=compose(first,prove(middle,newP));output=I(oldP,newP);assert rows[last]['formula']==output
assert sum(r['rule']=='IMPORT_CHECKED_P0' for r in rows)==1
assert [T[r['args'][0]][1] for r in rows if r['rule']=='GEN']==[30,29]
terms=[];pool={}
@lru_cache(None)
def put(j):
 z=T[j];key=tuple(z) if z[0]=='NUM' else(z[0],put(z[1]),put(z[2]))
 if key not in pool:assert len(terms)<50000;pool[key]=len(terms);terms.append(list(key))
 return pool[key]
serialized=[]
for r in rows:
 c=copy.deepcopy(r);c['formula']=put(r['formula'])
 if r['rule']=='CALL':c['args']=[put(x) for x in r['args']]
 elif r['rule']=='GEN':c['args']=[put(r['args'][0]),r['args'][1]]
 serialized.append(c)
defs={'OriginalC1P7415':put(oldP),'AlignedOldP29_30':put(middle),'CanonicalC1P7079':put(newP),'old_guard_fields':[put(x) for x in oldparts],'canonical_guard_fields':[put(x) for x in newparts]}
pins={a:p for a,(p,_) in spec.items()};pins['p0']=P0PIN
cert={'format':'c1-whole-p-forward-linked-v1','terms':terms,'parent_pins':pins,'proof':serialized,'endpoint':last,'output':put(output),'definitions':defs,'source_pins':g['manifest']['source'],'source_terms':{'original_C1_P':7415,'aligned_C1_P0':9149,'canonical_C1_P':7079,'canonical_C1_P0':7073},'p0_replay_source_sha256':P0GEN,'p0_input_manifest_sha256':g['MANIFESTPIN'],'whole_capture':{'Gamma_index':5,'old_bound':29,'fresh_bound':101},'meaning':'Exact actual C1 witness P7415 implies literal canonical C1 P7079 via paid outer17/21-to29/30 alpha, four source-identical contravariant guards and the fully replayed eleven-clause P0 implication9149-to7073. Same free witness27. IMPORT_CHECKED_P0 abbreviates its actual finite derivation, not a new premise or rule. No U/C1 axiom/X0, generic scope schema, numerical bound or kernel claim.'}
def check(c):
 assert c['parent_pins']==pins and c['definitions']==defs and c['source_pins']==cert['source_pins'] and c['source_terms']==cert['source_terms']
 assert c['p0_replay_source_sha256']==P0GEN and c['p0_input_manifest_sha256']==g['MANIFESTPIN'] and c['whole_capture']==cert['whole_capture']
 pm=g['canon'](c['terms']);done=[];imports=0;guard_seen=[]
 for j,r in enumerate(c['proof']):
  if r['rule']=='CALL':
   f=native(spec[r['parent']][0],r['export'],[pm[x] for x in r['args']])
   if(r['parent'],r['export'])in guard_exports:guard_seen.append((r['parent'],r['export']))
  elif r['rule']=='IMPORT_CHECKED_P0':f=p0formula;imports+=1
  elif r['rule']=='GEN':
   x,p=r['args'];assert type(p)is int and 0<=p<j and T[pm[x]][0]=='NUM';f=node('Q',pm[x],done[p])
  else:
   assert r['rule']=='MP';p,q=r['args'];assert type(p)is type(q)is int and 0<=p<j and 0<=q<j;a,b=arrow(done[p]);assert a==done[q];f=b
  assert f==pm[r['formula']];done.append(f)
 assert imports==1 and set(guard_seen)==set(guard_exports) and len(guard_seen)==4 and c['endpoint']==len(done)-1 and done[-1]==pm[c['output']]==output
check(cert);negative=[]
def bad(name,edit):
 c=copy.deepcopy(cert);edit(c)
 try:check(c)
 except(AssertionError,KeyError,IndexError,ValueError,TypeError):negative.append(name)
 else:raise AssertionError('accepted '+name)
bad('forged P0 pin',lambda c:c['parent_pins'].__setitem__('p0','0'*64))
bad('wrong C2 witness',lambda c:c['source_pins'].__setitem__('C1_witness',g['PINS']['w2']))
bad('C2 target scope',lambda c:c['source_terms'].__setitem__('canonical_C1_P',11490))
bad('unpaid outer alpha',lambda c:c['proof'][0].__setitem__('export','gamma0Identity'))
bad('invented axiom',lambda c:c['proof'][0].__setitem__('rule','AXIOM'))
bad('lost Gamma5 fresh label',lambda c:c['whole_capture'].__setitem__('fresh_bound',29))
bad('P0 assumed as HYP',lambda c:next(r for r in c['proof'] if r['rule']=='IMPORT_CHECKED_P0').__setitem__('rule','HYP'))
for alias in('well','subset'):
 j=next(j for j,r in enumerate(serialized) if r.get('parent')==alias)
 bad('wrong '+alias+' direction',lambda c,j=j:c['proof'][j].__setitem__('formula',defs['canonical_guard_fields'][2]))
for name in('domain29_toFixed','domain30_toFixed'):
 j=next(j for j,r in enumerate(serialized) if r.get('export')==name)
 bad('reversed '+name,lambda c,j=j,name=name:c['proof'][j].__setitem__('export',name.replace('toFixed','toActual')))
mi=next(j for j,r in enumerate(serialized) if r['rule']=='MP');gi=next(j for j,r in enumerate(serialized) if r['rule']=='GEN')
bad('MP future reference',lambda c:c['proof'][mi]['args'].__setitem__(0,len(serialized)))
bad('GEN future reference',lambda c:c['proof'][gi]['args'].__setitem__(1,len(serialized)))
bad('GEN wrong variable',lambda c:c['proof'][gi]['args'].__setitem__(0,defs['OriginalC1P7415']))
bad('wrong final premise',lambda c:c['proof'][-1]['args'].__setitem__(1,0))
bad('unproved whole U',lambda c:c.__setitem__('output',defs['CanonicalC1P7079']))
# Recheck an actual corrupted P0 assembly through its original full finite checker.
b=copy.deepcopy(p0);b['proof'][6]['index']=4
try:g['check'](b)
except(AssertionError,KeyError,IndexError,ValueError,TypeError):negative.append('corrupted actual P0 Gamma5 import')
else:raise AssertionError('corrupted P0 accepted')
assert len(g['cache'])==32
raw=(json.dumps(cert,separators=(',',':'))+'\n').encode();assert len(raw)<3*1048576 and time.monotonic()-START<25
p=H/'native-c1-whole-p-linked-certificate.json';assert not p.exists();p.write_bytes(raw)
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'WHOLE_C1_P_FINITE_LINK_PASS_PENDING_INDEPENDENT_REVIEW','certificate_sha256':hashlib.sha256(raw).hexdigest(),'bytes':len(raw),'terms':len(terms),'rows':len(serialized),'four_exact_guard_matches':True,'P0_and_all_eleven_children_replayed':True,'unique_native_parent_checks':g['native_checks'],'unique_native_parents':len(g['cache']),'negative_controls':negative,'seconds':time.monotonic()-START,'generator_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'scope':cert['meaning']}
p=H/'native-c1-whole-p-linked-generation.json';assert not p.exists();p.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report))
