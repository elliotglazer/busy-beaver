"""Five-row specialized-C2-U to canonical-C1-U composition. Parent closures remain modular."""
from pathlib import Path
from functools import lru_cache
from collections import Counter
from datetime import datetime,timezone
import ast,copy,hashlib,json,time
START=time.monotonic();W=Path(__file__).resolve().parents[3];H=Path(__file__).resolve().parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
FILES={
 'canonical':('lanes/k-schema/viable-alternative/x0-full-definition-block-v1.json','07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f'),
 'intermediate':('lanes/equality-seed/full-q-n-calculus/native-canonical-u-existsupport4097-to32-linked-certificate.json','ed38b035e0b1079a1daa78d89f586a7e42985d2323c6840a77fe03febb10a4c7'),
 'intake':('lanes/integration/q-whole-u-source-intake/whole-u-intake.json','073b833410a8c00011cf241d7728bb6e12717a158f726bd86a2df10032349c5a'),
 'independent_source':('lanes/integration/q-whole-u-stages-source-review/stage-source-manifest.json','e25b94110cbf741de75b44572be947b130b3df11e18e1b31d8e48e0cab708538'),
 'alpha':('lanes/integration/q-u-alpha-chain-complete/native-u-alpha-chain-complete-linked-certificate.json','22d6f03a52a74a8312dbdb6ebf221eed7bc968c60e6535c4e0c15a1409cf4a48'),
 'u_bridge':('lanes/integration/q-whole-u-complete/native-whole-u-complete-linked-certificate.json','b7813af0a02b0f6a56e794707084fc3fdb0d19fce622e1969c08fd4b9f8b3617'),
 'ops':('lanes/k-schema/viable-alternative/native-neighborhood-probe-change-certificate.json','65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c'),
 'checker':('lanes/logical-basis/bb195-metatheory/check-native-library-q218.py','b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750'),
 'native_reader':('lanes/equality-seed/full-q-n-calculus/review_native_implication_transport.py','e5c1ef4a68cd35245203af5062dd8320c0f258728b2aeda5e680889bd71e934e'),
 'base':('lanes/logical-basis/bb195-metatheory/native-r-only-library-q218.json','3616f0eacb87e4f1261621014cd2fd47f825f99a93a7cf698bfa063a97e99c36'),
 'source_audit':('lanes/k-schema/viable-alternative/q218-logical-delta-audit.json','a2583eccf6b374f3a90bdde22216e2d537fa88e3efe3bd3b72fb30829b8fcc29')}
docs={};inputs={}
for k,(f,pin)in FILES.items():
 p=W/f;b=p.read_bytes();assert hashlib.sha256(b).hexdigest()==pin and len(b)<3*1048576;inputs[k]={'file':f,'sha256':pin,'bytes':len(b)}
 if f.endswith('.json'):docs[k]=json.loads(b);assert len(docs[k].get('terms',[]))<50000
terms=[];pool={}
def mk(*t):
 if t not in pool:pool[t]=len(terms);terms.append(t)
 return pool[t]
def N(x):return mk('NUM',x)
F=N(1)
def I(a,b):return mk('I',a,b)
def Q(v,b):return mk('Q',N(v),b)
def neg(a):return I(a,F)
def AND(a,b):return neg(I(a,neg(b)))
def EX(v,b):return neg(Q(v,neg(b)))
def reader(c):
 @lru_cache(None)
 def at(j):
  t=c['terms'][j]
  if t[0]=='NUM':assert type(t[1])is int and t[1]>=0;return N(t[1])
  assert t[0]in('I','Q','R','E')and len(t)==3 and all(type(a)is int and 0<=a<j for a in t[1:]);return mk(t[0],at(t[1]),at(t[2]))
 return at
rd={k:reader(c)for k,c in docs.items()if 'terms'in c}
def pair(j,tag='I'):t=terms[j];assert t[0]==tag;return t[1:]
def both(j):a,f=pair(j);assert f==F;a,b=pair(a);b,f=pair(b);assert f==F;return a,b
def alld(j,v):w,b=pair(j,'Q');assert w==N(v);return pair(b)
def exd(j,v):q,f=pair(j);assert f==F;w,b=pair(q,'Q');assert w==N(v);b,f=pair(b);assert f==F;return both(b)
def fields(j):
 dr,j=alld(j,29);ds,j=alld(j,30);ws,j=pair(j);ps,j=pair(j);dt,j=exd(j,31);du,j=exd(j,32);wt,j=both(j);pt,un=both(j);return[dr,ds,ws,ps,dt,du,wt,pt,un]
def wrap(f):
 a,b,c,d,e,f,g,h,i=f
 return Q(29,I(a,Q(30,I(b,I(c,I(d,EX(31,AND(e,EX(32,AND(f,AND(g,AND(h,i))))))))))))
@lru_cache(None)
def free(j):
 t=terms[j]
 if t[0]=='NUM':assert j==F;return frozenset()
 if t[0]in('R','E'):return frozenset(terms[a][1]for a in t[1:])
 if t[0]=='I':return free(t[1])|free(t[2])
 return free(t[2])-{terms[t[1]][1]}
@lru_cache(None)
def labels(j):
 t=terms[j]
 if t[0]=='NUM':return frozenset()
 if t[0]in('R','E'):return frozenset(terms[v][1]for v in t[1:])
 if t[0]=='I':return labels(t[1])|labels(t[2])
 return labels(t[2])|{terms[t[1]][1]}
captures=[]
@lru_cache(None)
def substitute(j,a,b):
 if a==b or a not in free(j):return j
 t=terms[j]
 if t[0]in('R','E'):return mk(t[0],*[N(b if terms[v][1]==a else terms[v][1])for v in t[1:]])
 if t[0]=='I':return I(substitute(t[1],a,b),substitute(t[2],a,b))
 v=terms[t[1]][1];body=t[2];assert v!=a
 if v==b:
  z=max(labels(body)|{a,b})+1;captures.append([a,b,v,z]);body=substitute(body,v,z);v=z
 return Q(v,substitute(body,a,b))
# Recover raw C2 U from the complete original constant-map witness, then perform
# only the free22->27 substitution with its necessary bound27->4097 renaming.
j=rd['canonical'](docs['canonical']['roots']['X0Constant_X17'])
assert docs['canonical']['roots']['X0Constant_X17']==13472
for v in[19,20,21]:_,j=alld(j,v)
for _ in range(5):_,j=pair(j)
_,j=exd(j,22);_,j=exd(j,23);_,j=both(j);_,j=both(j);raw_c2,_=both(j)
assert raw_c2==rd['canonical'](13199)
source=substitute(raw_c2,22,27);assert captures==[[22,27,27,4097]]
middle=rd['intermediate'](docs['intermediate']['definitions']['OutputWholeU']);target=rd['canonical'](9325)
j=rd['canonical'](9457)
for side in docs['intake']['canonical_C1_to_U_path']:assert side in(1,2)and terms[j][0]in('I','Q');j=terms[j][side]
assert j==target and raw_c2!=target
assert free(source)==free(middle)==free(target)=={1,27}
assert wrap(fields(middle))==middle and wrap(fields(target))==target
assert fields(target)==[rd['canonical'](j)for j in[723,728,3209,8084,1006,1011,4246,9292,9301]]
for k,x in [('SpecializedCanonicalU',source),('IntermediateU',middle),('CanonicalU9325',target)]:
 assert rd['intake'](docs['intake']['definitions'][k])==x
 assert rd['independent_source'](docs['independent_source']['definitions'][k])==x
STAGES={'alpha':('specializedCanonicalUToAlignedIntermediate',I(source,middle),'complete-canonical-u-alpha-chain-linked-v1'),'u_bridge':('alignedIntermediateUToCanonicalU9325',I(middle,target),'exact-whole-u-modular-composition-linked-v1')}
def stage_interface(key,c):
 name,expected,fmt=STAGES[key];r=reader(c)
 assert c['format']==fmt and c['export']==name and type(c['endpoint'])is int and c['endpoint']==len(c['proof'])-1
 assert r(c['output'])==r(c['proof'][c['endpoint']]['formula'])==expected
 if key=='alpha':assert r(c['definitions']['U0'])==source and r(c['definitions']['U4'])==middle
 else:assert r(c['definitions']['IntermediateU'])==middle and r(c['definitions']['CanonicalU9325'])==target
 return expected
for k in STAGES:stage_interface(k,docs[k])
# Replay the actual generic native library. Stage closure replay is intentionally
# deferred to the independent bounded stage audits, never replaced by a receipt.
setup=[];checker=W/FILES['checker'][0]
for st in ast.parse(checker.read_text()).body:
 if isinstance(st,ast.Assign)and isinstance(st.targets[0],ast.Tuple):break
 setup.append(st)
ns={'__file__':str(checker)};exec(compile(ast.Module(body=setup,type_ignores=[]),str(checker),'exec'),ns)
tick=time.monotonic();done,sz,dp,counts=ns['ns']['replay'](docs['ops']);ops_seconds=time.monotonic()-tick;assert not counts.get('CODE_ALIAS_R00',0)
assert docs['ops']['source_pin']=='70cfd2c7fb18e49ac47d0e2ce9b578f4d3ef69943a8bad1efd72d167cea5ddfd'
def native_call(name,args):
 s=done[name];assert len(args)==len(s['parameters'])and not s['guards'];subst=dict(zip(s['parameters'],args))
 @lru_cache(None)
 def visit(j):
  if j in subst:return subst[j]
  t=docs['ops']['terms'][j];assert t[0]in('NUM','I','Q','R','E');return mk(*t)if t[0]=='NUM'else mk(t[0],visit(t[1]),visit(t[2]))
 for a,b in s['disequalities']:
  aa,bb=terms[visit(a)],terms[visit(b)];assert aa[0]==bb[0]=='NUM'and aa[1]!=bb[1]
 return visit(s['output'])
comp=native_call('composition',(source,middle,target));assert comp==I(I(source,middle),I(I(middle,target),I(source,target)))
values=[I(source,middle),I(middle,target),comp,I(I(middle,target),I(source,target)),I(source,target)]
rows=[{'rule':'CALL','parent':'alpha','export':STAGES['alpha'][0],'args':[],'formula':values[0]},{'rule':'CALL','parent':'u_bridge','export':STAGES['u_bridge'][0],'args':[],'formula':values[1]},{'rule':'CALL','parent':'ops','export':'composition','args':[source,middle,target],'formula':comp},{'rule':'MP','args':[2,0],'formula':values[3]},{'rule':'MP','args':[3,1],'formula':values[4]}]
st=[];sp={}
@lru_cache(None)
def put(j):
 t=terms[j];t=t if t[0]=='NUM'else(t[0],put(t[1]),put(t[2]))
 if t not in sp:sp[t]=len(st);st.append(list(t))
 return sp[t]
serial=[]
for r in rows:
 q=copy.deepcopy(r);q['formula']=put(q['formula'])
 if q['rule']=='CALL':q['args']=[put(a)for a in q['args']]
 serial.append(q)
cert={'format':'exact-specialized-u-to-canonical-modular-linked-v1','export':'specializedCanonicalC2UToCanonicalC1U','terms':st,'definitions':{'SpecializedCanonicalC2U':put(source),'AlignedIntermediateU':put(middle),'RawCanonicalC2U13199':put(raw_c2),'CanonicalU9325':put(target)},'parent_files':{k:FILES[k][0]for k in['alpha','u_bridge','ops']},'parent_pins':{k:FILES[k][1]for k in['alpha','u_bridge','ops']},'source_pins':{k:FILES[k][1]for k in['canonical','intermediate','intake','independent_source']},'proof':serial,'endpoint':4,'output':put(values[-1]),'modular_validation_requirements':{'stage_closures_replayed_here':False,'requires_independent_root_acceptance_of_stage_hashes':[FILES[k][1]for k in STAGES],'acceptance_records_are_not_inference_premises':True},'scope':'Five-row composition of the actual alpha-chain and whole-U bridge. Exact S(raw C2 U13199,22,27) implies raw C1 U9325; the antecedent is not asserted as a theorem. This file is ready for modular validation only when both exact stage proofs and this composition are independently accepted. No combined expensive closure replay, prior old-side implication/specialization proof, surrounding C1/X0, machine or kernel claim.'}
def check_join(c):
 for k in['format','export','definitions','parent_files','parent_pins','source_pins','modular_validation_requirements']:assert c[k]==cert[k]
 at=reader(c);v=[];deps=[];calls={}
 for j,r in enumerate(c['proof']):
  if r['rule']=='CALL':
   key=r['parent'];args=tuple(at(a)for a in r['args'])
   if key=='ops':result=native_call(r['export'],args)
   else:assert key in STAGES and r['export']==STAGES[key][0]and args==();result=stage_interface(key,docs[key])
   calls[j]=key;deps.append([])
  else:
   assert r['rule']=='MP'and len(r['args'])==2 and all(type(a)is int and 0<=a<j for a in r['args']);a,b=r['args'];x,result=pair(v[a]);assert x==v[b];deps.append([a,b])
  assert at(r['formula'])==result;v.append(result)
 assert len(v)==5 and c['endpoint']==4 and at(c['output'])==v[-1]==I(source,target)
 seen=set();todo=[4]
 while todo:
  j=todo.pop()
  if j not in seen:seen.add(j);todo.extend(deps[j])
 assert seen==set(range(5))and set(calls.values())=={'alpha','u_bridge','ops'}
check_join(cert);raw=(json.dumps(cert,separators=(',',':'))+'\n').encode();assert len(raw)<3*1048576 and len(st)<50000
out=H/'native-specialized-u-to-canonical-linked-certificate.json';out.open('xb').write(raw);saved=json.loads(out.read_bytes());check_join(saved)
negatives=[]
def reject(label,fn):
 try:fn()
 except(AssertionError,KeyError,TypeError,IndexError,ValueError):negatives.append(label)
 else:raise AssertionError('invalid composition accepted: '+label)
def corrupt(label,edit):
 c=copy.deepcopy(saved);edit(c);reject(label,lambda:check_join(c))
corrupt('stage treated as assumption',lambda c:c['proof'][0].__setitem__('rule','ASSUME'))
corrupt('wrong input-stage hash',lambda c:c['parent_pins'].__setitem__('alpha','0'*64))
corrupt('wrong output-stage export',lambda c:c['proof'][1].__setitem__('export','unprovedStageAlias'))
corrupt('reversed composition parameters',lambda c:c['proof'][2]['args'].reverse())
corrupt('missing first stage',lambda c:c['proof'][0].update(parent='u_bridge',export=STAGES['u_bridge'][0]))
corrupt('unsubstituted C2 source',lambda c:c['definitions'].__setitem__('SpecializedCanonicalC2U',c['definitions']['RawCanonicalC2U13199']))
corrupt('unconditional canonical U',lambda c:c.__setitem__('output',c['definitions']['CanonicalU9325']))
corrupt('future MP',lambda c:c['proof'][3]['args'].__setitem__(0,3))
corrupt('reversed MP',lambda c:c['proof'][4]['args'].reverse())
corrupt('false recursive-replay claim',lambda c:c['modular_validation_requirements'].__setitem__('stage_closures_replayed_here',True))
for key in STAGES:
 c=copy.deepcopy(docs[key])
 if key=='alpha':c['definitions']['U4']=c['definitions']['U0']
 else:c['definitions']['IntermediateU']=c['definitions']['CanonicalU9325']
 reject(key+' boundary changed',lambda:stage_interface(key,c))
for k,(f,pin)in FILES.items():assert sha(W/f)==pin
elapsed=time.monotonic()-START;assert elapsed<25
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'MODULAR_SPECIALIZED_U_COMPOSITION_PASS_PARENT_ACCEPTANCE_REQUIRED','producer_sha256':sha(Path(__file__)),'certificate_sha256':sha(out),'export':cert['export'],'proof_rows':5,'reachable_rows':5,'bytes':len(raw),'terms':len(st),'free_labels':[1,27],'inputs':inputs,'generic_native_library_templates':len(done),'generic_native_rows':sum(len(s['proof'])for s in docs['ops']['templates']),'generic_native_replay_seconds':ops_seconds,'source_capture_events':captures,'raw_source_positions':[13199,9325],'initial_U_claimed_as_theorem':False,'stage_native_closures_replayed':False,'modular_validation_requirements':cert['modular_validation_requirements'],'negative_controls':negatives,'seconds':elapsed,'scope':cert['scope']}
(H/'composition-receipt.json').open('x',encoding='utf-8').write(json.dumps(report,indent=2)+'\n')
print(json.dumps({k:v for k,v in report.items()if k!='inputs'},indent=2))
