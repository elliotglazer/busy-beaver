"""Exact original input-P chain, with actual recursively verified suppliers."""
from pathlib import Path
from functools import lru_cache
from datetime import datetime,timezone
import copy,hashlib,json,time
START=time.monotonic();HERE=Path(__file__).resolve().parent;W=HERE.parents[2]
OUT=HERE/'native-canonical-input-p-complete-linked-certificate.json';REC=HERE/'input-p-complete-generation.json'
assert not OUT.exists()and not REC.exists()
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
VP='lanes/integration/q-input-p0-complete/p0_native_linked_v3.py';VH='03137697bb52fcbfb773573ec7edbbae0d42cad146b9fea350e348f5f0ac62e4'
vp=W/VP;assert sha(vp)==VH
ns={'__file__':str(vp),'__name__':'linked_native_engine'};exec(compile(vp.read_text(encoding='utf-8-sig'),str(vp),'exec'),ns)
g=ns['source_context']();eng=ns['Engine'](g,start=START,limit=23)
ts=g['ts'];mk=g['mk'];N=g['N'];I=g['I'];Q=g['Q'];split=g['unpack'];sub=g['sub'];free=g['free']
P=g['nf'][3];T=g['of'][3];assert P==g['at']('canonical',8084)and T==g['at']('fields',1842)
v,b=split(P,'Q');assert v==N(31);First=Q(26,sub(b,31,26))
v,b=split(First,'Q');assert v==N(26);d,inner=split(b);v,b=split(inner,'Q');assert v==N(32)
Both=Q(26,I(d,Q(27,sub(b,32,27))))
assert all(free(x)=={1,29}for x in[P,First,Both,T])
DEFS={'CanonicalInputP8084':P,'FirstOuterAlignedP':First,'BothOuterAlignedP':Both,'IntermediateInputP1842':T}
IP='lanes/integration/q-canonical-input-p-enclosing/enclosing-input-p-intake.json';IH='26c524f2f972c11b5bf4c5863bd69750dd720f1d706d95e4e3e584d05a84bdb4'
assert sha(W/IP)==IH;intake=json.loads((W/IP).read_bytes());im=g['load_dag'](intake)
assert all(im[intake['definitions'][k]]==v for k,v in DEFS.items())
assert im[intake['definitions']['final_input_p_required']]==I(P,T)
AP='review/q-input-p-outer-accepted-20261119.json';AH='302b74ca8f368b07d8d62ffae93d66c93fee44a9b6d3bc519af9c5d8327029b7';assert sha(W/AP)==AH
# The acceptance record is provenance only. The actual proofs are replayed below.
PARENTS={
 'outer_first':('lanes/integration/q-input-p-outer/native-input-p-outer-first-v2-certificate.json','695220cb721324e88e548d155bec441d46a335a9dcee8adc685fe8b5b743d7d3','canonicalInputPFirstOuterAlignment'),
 'outer_second':('lanes/integration/q-input-p-outer/native-input-p-outer-second-certificate.json','54da3fefab400aa9fe2e436cb93fc52cd47fe0195d96be54ee2f7ad8ddb36022','canonicalInputPSecondOuterFullAlignment'),
 'guard_assembly':('lanes/integration/q-input-p-guard-assembly/native-input-p-guard-assembly-linked-certificate.json','b0003ea4a494ad0a8c5a61b98534b7fe5f86835a153034658afee52e2fb7db5f','canonicalInputPAlignedToIntermediate'),
 'ops':('lanes/k-schema/viable-alternative/native-neighborhood-probe-change-certificate.json','65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c','composition')}
PINS={k:v[1]for k,v in PARENTS.items()};FILES={k:v[0]for k,v in PARENTS.items()}
def formula(k,n,args):
 p,pin,name=PARENTS[k];assert n==name;return eng.call(p,pin,n,tuple(args))
rows=[]
def call(k,args=()):
 name=PARENTS[k][2];f=formula(k,name,args);rows.append({'rule':'CALL','parent':k,'export':name,'args':list(args),'formula':f});return len(rows)-1
def mp(a,b):
 x,y=split(rows[a]['formula']);assert x==rows[b]['formula'];rows.append({'rule':'MP','args':[a,b],'formula':y});return len(rows)-1
def compose(a,b):
 x,y=split(rows[a]['formula']);yy,z=split(rows[b]['formula']);assert y==yy
 return mp(mp(call('ops',[x,y,z]),a),b)
a=call('outer_first');assert rows[a]['formula']==I(P,First)
b=call('outer_second');assert rows[b]['formula']==I(First,Both)
c=call('guard_assembly');assert rows[c]['formula']==I(Both,T)
final=compose(compose(a,b),c);assert rows[final]['formula']==I(P,T)
terms=[];pool={}
@lru_cache(None)
def put(j):
 t=ts[j];u=t if t[0]=='NUM'else(t[0],put(t[1]),put(t[2]));assert u[0]in('NUM','I','Q','R','E')
 if u not in pool:assert len(terms)<50000;pool[u]=len(terms);terms.append(list(u))
 return pool[u]
serial=[]
for r in rows:
 rr=copy.deepcopy(r);rr['formula']=put(r['formula'])
 if r['rule']=='CALL':rr['args']=[put(j)for j in r['args']]
 serial.append(rr)
SP={'canonical_X0':g['SOURCE']['canonical'][1],'intermediate_U':g['SOURCE']['whole_u'][1],'field_intake':g['SOURCE']['fields'][1],'enclosing_intake':IH}
POSITIONS={'canonical_input_p':8084,'intermediate_input_p':1842,'outer_alignment':[[31,26],[32,27]],'free_labels':[1,29]}
cert={'format':'complete-canonical-input-p-original-chain-linked-v1','export':'canonicalInputPToIntermediate','terms':terms,'parent_pins':PINS,'parent_files':FILES,'source_pins':SP,'source_positions':POSITIONS,'definitions':{k:put(v)for k,v in DEFS.items()},'proof':serial,'endpoint':final,'output':put(I(P,T)),'scope':'Exact original CanonicalInputP8084 -> IntermediateInputP1842 through two paid outer alignments and the complete paid guard/domain/P0 assembly. No enclosing whole-U, X0, literal-machine or kernel theorem.'}
def check(c):
 assert c['format']==cert['format']and c['export']==cert['export']and c['parent_pins']==PINS and c['parent_files']==FILES
 assert c['source_pins']==SP and c['source_positions']==POSITIONS
 cm=g['load_dag'](c);assert {k:cm[v]for k,v in c['definitions'].items()}==DEFS
 vals=[];deps=[];calls={}
 for j,r in enumerate(c['proof']):
  if r['rule']=='CALL':v=formula(r['parent'],r['export'],[cm[z]for z in r['args']]);deps.append([]);calls[j]=r['parent']
  else:
   assert r['rule']=='MP';a=r['args'];assert len(a)==2 and all(type(z)is int and 0<=z<j for z in a)
   x,v=split(vals[a[0]]);assert x==vals[a[1]];deps.append(a)
  assert v==cm[r['formula']];vals.append(v)
 assert c['endpoint']==len(vals)-1 and vals[-1]==cm[c['output']]==I(P,T)
 reached=set();todo=[c['endpoint']]
 while todo:
  j=todo.pop()
  if j not in reached:reached.add(j);todo.extend(deps[j])
 assert reached==set(range(len(vals)))and {calls[j]for j in reached if j in calls}==set(PARENTS)
 return len(reached)
check(cert);raw=(json.dumps(cert,separators=(',',':'))+'\n').encode();assert len(raw)<3*1048576 and len(terms)<50000
OUT.write_bytes(raw);pin=sha(OUT);saved=json.loads(OUT.read_bytes());check(saved)
proof=eng.prove(str(OUT.relative_to(W)),pin);assert proof['formula']==I(P,T)
negative=[]
def reject(label,edit):
 q=copy.deepcopy(saved);edit(q)
 try:check(q)
 except(AssertionError,KeyError,IndexError,TypeError,ValueError):negative.append(label)
 else:raise AssertionError(('corruption accepted',label))
mi=next(j for j,r in enumerate(serial)if r['rule']=='MP')
reject('forged guard-assembly pin',lambda q:q['parent_pins'].__setitem__('guard_assembly','0'*64))
reject('first alignment replaced by second',lambda q:q['proof'][0].update(parent='outer_second',export=PARENTS['outer_second'][2]))
reject('second alignment replaced by guard proof',lambda q:q['proof'][1].update(parent='guard_assembly',export=PARENTS['guard_assembly'][2]))
reject('unproved substitution',lambda q:q['proof'][0].__setitem__('rule','SUBST'))
reject('future MP premise',lambda q:q['proof'][mi]['args'].__setitem__(0,mi))
reject('reversed MP',lambda q:q['proof'][mi]['args'].reverse())
reject('original source replaced by aligned source',lambda q:q['definitions'].__setitem__('CanonicalInputP8084',q['definitions']['BothOuterAlignedP']))
reject('unconditional target',lambda q:q.__setitem__('output',q['definitions']['IntermediateInputP1842']))
assert time.monotonic()-START<25
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'EXACT_ORIGINAL_INPUT_P_CHAIN_PASS_PENDING_INDEPENDENT_REVIEW','producer_sha256':sha(Path(__file__)),'verifier_file':VP,'verifier_sha256':VH,'certificate_sha256':pin,'export':cert['export'],'source_pins':SP,'source_positions':POSITIONS,'parent_pins':PINS,'parent_files':FILES,'outer_acceptance_provenance':{'path':AP,'sha256':AH},'linked_rows':len(rows),'reachable_linked_rows':check(saved),'bytes':len(raw),'serialized_terms':len(terms),'unique_replayed_files':eng.files,'recursive_metrics':eng.metrics,'native_guard_checks':eng.guard_checks,'negative_controls':negative,'seconds':time.monotonic()-START,'scope':cert['scope']}
REC.write_text(json.dumps(report,indent=2)+'\n',encoding='utf-8')
print(json.dumps({k:report[k]for k in['status','producer_sha256','certificate_sha256','export','linked_rows','bytes','serialized_terms','native_guard_checks','negative_controls','seconds','scope']},indent=2));print('receipt_sha256',sha(REC))
