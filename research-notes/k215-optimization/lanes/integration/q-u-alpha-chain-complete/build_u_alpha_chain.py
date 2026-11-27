"""Paid composition of four existing closed U-alpha implications."""
from pathlib import Path
from functools import lru_cache
from datetime import datetime,timezone
import copy,hashlib,json,time
from u_alpha_native_linked import source_context,Engine,LEGACY,NATIVE,legacy_files,ROOT_PATH
START=time.monotonic();HERE=Path(__file__).resolve().parent;W=HERE.parents[2]
OUT=W/ROOT_PATH;REC=HERE/'complete-generation.json';assert not OUT.exists()and not REC.exists()
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
vp=HERE/'u_alpha_native_linked.py';assert sha(vp)=='41905de7383471274a125461b3d516c686d9427b76f7c2ae373ec210c461585f'
# Saved whole-parent replay timings sum to4.24s; allow up to23s for this full stage.
g=source_context();eng=Engine(g,start=START,limit=23)
ts=g['ts'];I=g['I'];N=g['N'];mk=g['mk'];split=g['imp'];chain=g['chain']
keys=['outer','support','graph','exist_support'];pins=list(LEGACY)
PARENTS={key:(LEGACY[pin]['path'],pin,LEGACY[pin]['selector'])for key,pin in zip(keys,pins)}
PARENTS['ops']=('lanes/k-schema/viable-alternative/native-neighborhood-probe-change-certificate.json','65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c','composition')
FILES={k:v[0]for k,v in PARENTS.items()};PINS={k:v[1]for k,v in PARENTS.items()}
def formula(k,n,args):
 p,pin,selector=PARENTS[k];assert n==selector
 return eng.call(p,pin,n,tuple(args))
rows=[]
def add(rule,args,f,**kw):rows.append({'rule':rule,'args':list(args),'formula':f,**kw});return len(rows)-1
def call(k,n,args):return add('CALL',args,formula(k,n,args),parent=k,export=n)
def use(k):return call(k,PARENTS[k][2],[])
def mp(a,b):x,y=split(rows[a]['formula']);assert x==rows[b]['formula'];return add('MP',[a,b],y)
def compose(a,b):
 x,y=split(rows[a]['formula']);yy,z=split(rows[b]['formula']);assert y==yy
 return mp(mp(call('ops','composition',[x,y,z]),a),b)
leaves=[]
for i,k in enumerate(keys):
 leaf=use(k);assert rows[leaf]['formula']==I(chain[i],chain[i+1]);leaves.append(leaf)
endpoint=leaves[0]
for leaf in leaves[1:]:endpoint=compose(endpoint,leaf)
expected=I(chain[0],chain[-1]);assert rows[endpoint]['formula']==expected
D={f'U{i}':v for i,v in enumerate(chain)}
D.update(OriginalCanonicalC2U13199=g['nu'],CaptureSafeH27=g['H27'],CanonicalC1U9325=g['canonical'])
assert chain[-1]!=g['canonical']and all(g['free'](v)=={1,27}for v in chain)
terms=[];pool={}
@lru_cache(None)
def put(j):
 t=ts[j];v=t if t[0]=='NUM'else(t[0],put(t[1]),put(t[2]))
 if v not in pool:assert len(terms)<50000;pool[v]=len(terms);terms.append(list(v))
 return pool[v]
serial=[]
for r in rows:
 rr=copy.deepcopy(r);rr['formula']=put(r['formula'])
 if rr['rule']=='CALL':rr['args']=[put(j)for j in rr['args']]
 serial.append(rr)
sourcepins={k:v['sha256']for k,v in g['seen'].items()}
scope='Closed exact S(canonicalC2U13199,22,27) -> aligned intermediateU using all four existing actual native alpha transports and three paid compositions. Does not reach canonical C1U9325 or assert an unconditional U. No full P/U-field dependency, X0, machine or kernel theorem.'
cert={'format':'complete-canonical-u-alpha-chain-linked-v1','export':'specializedCanonicalUToAlignedIntermediate','terms':terms,'parent_pins':PINS,'parent_files':FILES,'source_pins':sourcepins,'definitions':{k:put(v)for k,v in D.items()},'proof':serial,'endpoint':endpoint,'output':put(expected),'scope':scope}
def check(c):
 assert c['format']==cert['format']and c['export']==cert['export']and c['parent_pins']==PINS and c['parent_files']==FILES and c['source_pins']==sourcepins
 cm=g['load_dag'](c);assert{k:cm[v]for k,v in c['definitions'].items()}==D
 result=[];deps=[];used={}
 for j,r in enumerate(c['proof']):
  a=r['args']
  if r['rule']=='CALL':v=formula(r['parent'],r['export'],[cm[x]for x in a]);deps.append([]);used[j]=r['parent']
  else:
   assert r['rule']=='MP'and len(a)==2 and all(type(x)is int and 0<=x<j for x in a)
   x,v=split(result[a[0]]);assert x==result[a[1]];deps.append(a)
  assert v==cm[r['formula']];result.append(v)
 assert c['endpoint']==len(result)-1 and result[-1]==cm[c['output']]==expected
 reached=set();todo=[c['endpoint']]
 while todo:
  j=todo.pop()
  if j not in reached:reached.add(j);todo.extend(deps[j])
 assert reached==set(range(len(result)))and{used[j]for j in reached if j in used}==set(PARENTS)
 return len(reached)
raw=(json.dumps(cert,separators=(',',':'))+'\n').encode();assert len(raw)<3*1048576 and len(terms)<50000
check(cert)
with OUT.open('xb')as f:f.write(raw)
pin=sha(OUT);saved=json.loads(OUT.read_bytes());check(saved)
complete=eng.prove(ROOT_PATH,pin);assert complete['formula']==expected
negative=[]
def reject(label,edit):
 bad=copy.deepcopy(saved);edit(bad);bad['terms']=copy.deepcopy(terms)
 try:check(bad)
 except(AssertionError,KeyError,IndexError,TypeError,ValueError):negative.append(label)
 else:raise AssertionError(('accepted corruption',label))
mi=next(i for i,r in enumerate(serial)if r['rule']=='MP')
reject('forged transport pin',lambda q:q['parent_pins'].__setitem__('outer','0'*64))
reject('wrong actual legacy selector',lambda q:q['proof'][0]['export'].__setitem__('endpoint',0))
reject('unpaid raw alpha',lambda q:q['proof'][0].__setitem__('rule','ALPHA'))
reject('unpaid raw substitution',lambda q:q['proof'][0].__setitem__('rule','SUBST'))
reject('future MP premise',lambda q:q['proof'][mi]['args'].__setitem__(0,mi))
reject('skipped middle transport',lambda q:q['proof'][1].update(parent='graph',export=PARENTS['graph'][2]))
reject('unconditional aligned U',lambda q:q.__setitem__('output',put(chain[-1])))
reject('reversed chain',lambda q:q.__setitem__('output',put(I(chain[-1],chain[0]))))
reject('unsupported canonical C1U9325 conclusion',lambda q:q.__setitem__('output',put(I(chain[0],g['canonical']))))
reject('source omits initial capture safe specialization',lambda q:q['definitions'].__setitem__('U0',put(g['nu'])))
reject('changed shared intermediate',lambda q:q['definitions'].__setitem__('U2',put(chain[1])))
# Exercise the fixed legacy format and parent whitelist without replaying a receipt.
legacy0=eng.cache[pins[0]]['certificate']
for label,edit in [('unlisted legacy format',lambda q:q.__setitem__('format','unchecked-alpha')),('unlisted legacy parent',lambda q:q['parent_pins'].__setitem__('ops','0'*64)),('unlisted legacy endpoint',lambda q:q.__setitem__('endpoint',0))]:
 bad=copy.deepcopy(legacy0);edit(bad)
 try:legacy_files(pins[0],bad)
 except(AssertionError,KeyError,IndexError,TypeError,ValueError):negative.append(label)
 else:raise AssertionError(label)
# Bypass the native cache and directly reject a deleted guard and an open hypothesis.
sourcepin=LEGACY[pins[0]]['pins']['source'];base=eng.cache[sourcepin]['certificate']
for label,edit in [('actual native source guard deletion',lambda q:q['templates'][-1]['disequalities'].pop(0)),('actual native open HYP',lambda q:q['templates'][-1]['proof'][0].__setitem__('rule','HYP'))]:
 bad=copy.deepcopy(base);edit(bad)
 try:eng.native_replay(bad)
 except(AssertionError,KeyError,IndexError,TypeError,ValueError):negative.append(label)
 else:raise AssertionError(label)
assert time.monotonic()-START<25
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'FOUR_U_ALPHA_TRANSPORTS_COMPOSED_ACTUAL_NATIVE_PASS_PENDING_REVIEW','generator_sha256':sha(Path(__file__)),'verifier_sha256':sha(vp),'certificate_sha256':pin,'export':cert['export'],'initial_free_labels':[1,27],'target_free_labels':[1,27],'linked_rows':len(rows),'reachable_linked_rows':check(saved),'bytes':len(raw),'serialized_terms':len(terms),'source_pins':sourcepins,'direct_parent_files':FILES,'direct_parent_pins':PINS,'recursive_files':eng.files,'recursive_metrics':eng.metrics,'native_guard_checks':eng.guard_checks,'negative_controls':negative,'seconds':time.monotonic()-START,'prior_replay_timing_estimate_seconds':4.241,'scope':scope}
with REC.open('x',encoding='utf-8')as f:json.dump(report,f,indent=2);f.write('\n')
print(json.dumps({k:report[k]for k in['status','certificate_sha256','export','linked_rows','bytes','serialized_terms','native_guard_checks','negative_controls','seconds']},indent=2));print('receipt_sha256',sha(REC))
