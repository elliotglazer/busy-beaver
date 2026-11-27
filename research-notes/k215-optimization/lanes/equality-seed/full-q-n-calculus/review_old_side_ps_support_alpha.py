"""Independent source and actual finite-parent audit of one support-alpha consumer."""
from pathlib import Path
from functools import lru_cache
import ast,copy,hashlib,json,time
SELF=Path(__file__).resolve();START=time.monotonic();H=SELF.parent
seed=H/'review_old_side_ps_support_transport.py'
assert hashlib.sha256(seed.read_bytes()).hexdigest()=='22a212f5b9d3e1671300680faf7707e2078291f5df3c3f8b34ec5076eea9734e'
exec(compile(seed.read_text(encoding='utf-8-sig').split('\nreader=M/')[0],str(seed),'exec'),globals())
CP='046c784f64ea1e0c362c7caf1ff6dc7a427afb11ce5411a19cbbb9a8edc06f3b'
C=load(M/'native-old-side-ps-support-alpha-linked-certificate.json',CP)
assert hashlib.sha256((M/'native-old-side-ps-support-alpha-linked-proof.txt').read_bytes()).hexdigest()=='8e88898cc7fb8afad7307b15d625b7037866d7e47d8c175c08e25c7ca13d8ea5'
assert hashlib.sha256((M/'build-native-old-side-ps-support-alpha-linked-v2.py').read_bytes()).hexdigest()=='a56de385595d2bc6a8d2bcb6d7e1e4212ebd292440afa00942d74ad8a0084b91'
A=Q(20,BODY);B=Q(21,TARGET);GOAL=I(A,B)
assert A==si(1069)and fv(A)==fv(B)=={1,17,40}
assert 21 in labs(p02)and 20 not in labs(p02)and sub(p02,20,21)==p02
@lru_cache(None)
def capture_nodes(j):
 a=t[j]
 if a[0]=='I':return capture_nodes(a[1])|capture_nodes(a[2])
 if a[0]=='Q':
  z=t[a[1]][1];b=a[2]
  if z==20 or 20 not in fv(b):return frozenset()
  return capture_nodes(b)|(frozenset({j})if z==21 else frozenset())
 return frozenset()
assert not capture_nodes(BODY)
PINS={'transport':'6e379937e5cb085dea53ce8c0297bfbff3f940c9470f2fc360456469a459133b','target_vacuity':'67aaa1bfdc4325d1eb1aa18d055dfc72c7d7e822d56c3e8dd932f5aaf11524e6','source_vacuity':'88cc870011694c9d1ca10df15e57ddcaccb6d1f57bcb9bef661ce93e79f68a9a','ops':BP}
FILES={'transport':M/'native-old-side-ps-support20-to21-transport-certificate.json','target_vacuity':M/'native-old-side-ps-support20-to21-target-vacuity-certificate.json','source_vacuity':M/'native-old-side-ps-support20-to21-source-vacuity-certificate.json','ops':K/'native-neighborhood-probe-change-certificate.json'}
EXPORTS={'transport':{'oldSidePSSupport20To21ConditionalTransport'},'target_vacuity':{'oldSidePSSupport20To21TargetVacuity'},'source_vacuity':{'oldSidePSSupport20To21SourceVacuity'},'ops':{'exchange','nativeSpecializationQuantifiedInputs','nativeAlphaLiftQuantifiedInputs'}}
reader=M/'check-native-library-q218.py';RP='b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750';assert hashlib.sha256(reader.read_bytes()).hexdigest()==RP
rb=[]
for st in ast.parse(reader.read_text()).body:
 if isinstance(st,ast.Assign)and isinstance(st.targets[0],ast.Tuple):break
 rb.append(st)
ns={'__file__':str(reader)};exec(compile(ast.Module(body=rb,type_ignores=[]),str(reader),'exec'),ns);replay=ns['ns']['replay']
libs={};native=[]
for key,path in FILES.items():
 d=load(path,PINS[key]);assert len(d['terms'])<=50000
 assert d['source_pin']=='70cfd2c7fb18e49ac47d0e2ce9b578f4d3ef69943a8bad1efd72d167cea5ddfd'
 if key!='ops':
  assert d['templates'][:97]==base['templates']and d['terms'][:len(base['terms'])]==base['terms']
  assert d['parent_certificate_sha256']==BP
  iz=import_terms(d)
  for n,v in {'SourceBody':BODY,'TargetBody':TARGET,'UnchangedSourceP0':p02,'SourcePS':ps2,'TargetC1PS':ps1}.items():assert iz(d['definitions'][n])==v
 done,sz,dp,ct=replay(d);assert not ct.get('CODE_ALIAS_R00',0)
 libs[key]=(d,done);native.append({'parent':key,'path':str(path.relative_to(W)),'sha256':PINS[key],'templates':len(done),'rows':sum(len(r['proof'])for r in d['templates'])})
 assert time.monotonic()-START<20

def inst(key,name,args,record=None):
 assert key in EXPORTS and name in EXPORTS[key]
 d,done=libs[key];s=done[name];assert len(args)==len(s['parameters'])and not s['guards']
 env=dict(zip(s['parameters'],args))
 @lru_cache(None)
 def conv(j):
  if j in env:return env[j]
  z=d['terms'][j]
  if z[0]=='NUM':return node(*z)
  assert z[0]in('I','Q','R','E');return node(z[0],conv(z[1]),conv(z[2]))
 guards=[]
 for a,b in s['disequalities']:
  aa,bb=t[conv(a)],t[conv(b)];assert aa[0]==bb[0]=='NUM'and aa[1]!=bb[1];guards.append([aa[1],bb[1]])
 if record is not None:record.append({'parent':key,'export':name,'guards':guards})
 return conv(s['output'])
expected_inputs={'transport':I(GUARD,I(BODY,TARGET)),'target_vacuity':I(TARGET,Q(20,TARGET)),'source_vacuity':I(BODY,Q(21,BODY))}
for key,v in expected_inputs.items():assert inst(key,next(iter(EXPORTS[key])),[])==v
# The exact operations are checked by their formulas, not their prose names.
assert inst('ops','nativeSpecializationQuantifiedInputs',[num(20),num(21),BODY,TARGET])==I(Q(20,I(BODY,I(GUARD,TARGET))),I(Q(20,I(TARGET,Q(20,TARGET))),I(A,TARGET)))
assert inst('ops','nativeAlphaLiftQuantifiedInputs',[num(20),num(21),BODY,TARGET])==I(Q(20,I(BODY,Q(21,BODY))),I(Q(21,I(A,TARGET)),GOAL))
REVIEW={
 'transport':['old-side-ps-support-transport-independent-review.txt','9030db9348dbe6af2d17b6394e17c73226244a3d626f90bc0d9d43b3def29390','old-side-ps-support-transport-independent-check.json','2277d70179f30231c779065954720e81f5fd2b78891f87fb3fdcb04b3bf7ab4d'],
 'target_vacuity':['old-side-ps-support-target-vacuity-independent-review.txt','2e5a27729a8e0788375e4ee32da2c0286bbbe05c25ae6e2f4ce163572b8cf83a','old-side-ps-support-target-vacuity-independent-check.json','eaaa823ae0e45441d462e2956a84fae49bd76a974886ce89ea038c2364e264c9'],
 'source_vacuity':['old-side-ps-support-source-vacuity-independent-review.txt','0382987b017935cbd534d071f46485f9047098b1bb37d1b22d5464108b01d1e2','old-side-ps-support-source-vacuity-independent-check.json','6b7b1765a3196ea0e9dc3b52f520b7ed7cb4cfc6a122d2b37e239dd2895ee870']}
for values in REVIEW.values():
 for i in(0,2):assert hashlib.sha256((H/values[i]).read_bytes()).hexdigest()==values[i+1]
# These files are administrative source gates. Formula derivation uses libs only.
POS={'source_PS':1071,'selected_Q20':1069,'source_body':1068,'unchanged_P0':1065}
def check(z,record=False):
 assert z['format']=='exact-old-side-ps-quantified-support-alpha-v1'and z['parent_pins']==PINS
 assert z['source_specialization_sha256']==SP and z['source_positions']==POS and z['review_gates']==REVIEW
 assert len(z['terms'])<=50000
 for j,r in enumerate(z['terms']):
  if r[0]=='NUM':assert len(r)==2 and type(r[1])is int and r[1]>=0
  else:assert len(r)==3 and r[0]in('I','Q','R','E')and all(type(k)is int and 0<=k<j for k in r[1:])
 iz=import_terms(z)
 for k,v in {'SourceBodyC1068':BODY,'CaptureSafeTargetBody':TARGET,'UnchangedSourceP0':p02,'SourceQuantifiedQ20':A,'TargetQuantifiedQ21':B}.items():assert iz(z['definitions'][k])==v
 done=[];gens=[];calls=[];imports=[]
 for j,r in enumerate(z['proof']):
  if r['rule']=='CALL':
   f=inst(r['parent'],r['export'],list(map(iz,r['args'])),calls if record else None)
   if r['parent']!='ops':imports.append(r['parent'])
  elif r['rule']=='MP':
   p,q=r['args'];assert type(p)is type(q)is int and 0<=p<j and 0<=q<j;a,f=parts(done[p]);assert a==done[q]
  else:
   assert r['rule']=='GEN';v,p=r['args'];assert type(p)is int and 0<=p<j and t[iz(v)][0]=='NUM'
   f=node('Q',iz(v),done[p]);gens.append([j,t[iz(v)][1],p])
  assert f==iz(r['formula']);done.append(f)
 assert len(done)==15 and z['endpoint']==14 and iz(z['output'])==done[14]==GOAL
 assert imports==['transport','target_vacuity','source_vacuity']
 assert gens==[[3,20,2],[5,20,4],[10,20,9],[11,21,8]]
 assert done[8]==I(A,TARGET)and done[3]==Q(20,I(BODY,I(GUARD,TARGET)))
 return calls
calls=check(C,True);neg=[]
def reject(label,edit):
 assert time.monotonic()-START<20
 z=copy.deepcopy(C);edit(z)
 try:check(z)
 except(AssertionError,KeyError,IndexError,ValueError,TypeError):neg.append(label)
 else:raise AssertionError(('corruption accepted',label))
reject('wrong source pin',lambda z:z.__setitem__('source_specialization_sha256','0'*64))
reject('forged parent hash',lambda z:z['parent_pins'].__setitem__('source_vacuity','0'*64))
reject('wrong P0 capture',lambda z:z['definitions'].__setitem__('UnchangedSourceP0',z['definitions']['CaptureSafeTargetBody']))
reject('receipt as export',lambda z:z['proof'][0].__setitem__('export','INDEPENDENT_PASS'))
reject('invented alpha rule',lambda z:z['proof'][0].__setitem__('rule','ALPHA'))
reject('open hypothesis',lambda z:z['proof'][0].__setitem__('rule','HYP'))
reject('self MP',lambda z:z['proof'][2]['args'].__setitem__(0,2))
reject('future GEN',lambda z:z['proof'][3]['args'].__setitem__(1,3))
reject('wrong GEN label',lambda z:z['proof'][3]['args'].__setitem__(0,z['proof'][11]['args'][0]))
reject('swapped vacuity premise',lambda z:z['proof'][4].update(parent='source_vacuity',export='oldSidePSSupport20To21SourceVacuity'))
reject('wrong specialization label',lambda z:z['proof'][6]['args'].__setitem__(0,z['proof'][6]['args'][1]))
reject('omitted vacuity consumption',lambda z:z['proof'][8]['args'].__setitem__(1,3))
reject('unconditional quantified target',lambda z:z.__setitem__('output',z['definitions']['TargetQuantifiedQ21']))
reject('unquantified target',lambda z:z.__setitem__('output',z['definitions']['CaptureSafeTargetBody']))
# Independent direct native checks bypass the successful parent cache.
for label,kind in [('actual source parent missing guard','guard'),('actual source parent wrong GEN','gen'),('actual source parent alpha overclaim','alpha')]:
 z=copy.deepcopy(libs['source_vacuity'][0]);r=z['templates'][-1]
 if kind=='guard':r['disequalities'].pop(20)
 elif kind=='gen':
  j=next(j for j,a in enumerate(r['proof'])if a['rule']=='GEN');r['proof'][j]['args'][1]=j
 else:
  nums={v[1]:j for j,v in enumerate(z['terms'])if v[0]=='NUM'};a=z['definitions']['SourceBody'];b=z['definitions']['TargetBody']
  def add(v):z['terms'].append(v);return len(z['terms'])-1
  r['output']=add(['I',add(['Q',nums[20],a]),add(['Q',nums[21],b])])
 try:replay(z)
 except(AssertionError,KeyError,IndexError,ValueError,TypeError):neg.append(label)
 else:raise AssertionError(('native corruption accepted',kind))
assert len(t)<=50000 and time.monotonic()-START<25
report={'status':'INDEPENDENT_FINITE_LINKED_NATIVE_PASS','certificate_sha256':CP,'source_positions':POS,'free_labels':[1,17,40],'P0_bound21_retained':True,'selected_substitution_capture_events':[],'actual_native_parents':native,'native_parent_guard_instances':calls,'linked_rows':15,'closed_GENs':[[3,20,2],[5,20,4],[10,20,9],[11,21,8]],'negative_controls':neg,'working_terms':len(t),'seconds':time.monotonic()-START,'reader_sha256':hashlib.sha256(SELF.read_bytes()).hexdigest(),'scope':'Only Q20 C1068 -> Q21 S(C1068,20,21). Outer D17/Q17 lift, PS, U and kernel formalization remain separate.'}
rp=H/'old-side-ps-support-alpha-independent-check.json'
with rp.open('x',encoding='utf-8')as f:f.write(json.dumps(report,indent=2)+'\n')
rh=hashlib.sha256(rp.read_bytes()).hexdigest()
note=f'''Independent quantified old-side support-alpha review: PASS

Certificate {CP} proves exactly Q20 C1068 -> Q21 S(C1068,20,21), with free labels1,17,40. I recovered the source body through the actual specialized U/PS/Q17/Q20 path. Independent capture-safe substitution leaves the entire P0_1065 unchanged, including its bound21 subformulas; there is no capture event because that tail contains no label20. This source comparison is not a proof rule.

The three closed input proofs and actual97-template operations library65bb0af1 were fully replayed under the unchanged strict Q218 reader. All imported conclusions and concrete numeral guards were checked. The operations used are exchange, nativeSpecializationQuantifiedInputs and nativeAlphaLiftQuantifiedInputs; their exact quantified hypotheses and directions were reconstructed. The99-template conjunction extension6c1a1f09 is not needed by this packet. Administrative review hashes were checked only as gates, never treated as proof premises.

All15 link rows replay. Transport is exchanged and closed-GEN20 lifted; target vacuity is closed-GEN20 lifted to feed actual specialization. The source-vacuity proof is closed-GEN20 lifted, and specialization is closed-GEN21 lifted, before actual alpha-lift and MP. GEN positions/labels are exactly3/20,5/20,10/20,11/21, each acting on an earlier closed derivation. No HYP, SUBST or primitive Alpha rule occurs.

The producer's v2 change was read: it normalizes only tuple/list administrative comparisons and checks saved JSON readback; certificate bytes remain unchanged. This independent review runs no producer generator or checker.

All four actual libraries, the15 rows and{len(neg)} targeted negatives passed in {report['seconds']:.3f} seconds. Controls include invalid GEN/MP, vacuity direction/consumption errors, receipt-as-export, claimed stronger conclusions, and direct native corruptions of a real source-vacuity parent including a missing guard. Inputs stay below3MiB, source/working terms below50k, with no heavy aggregate split, expanded proof tree, Lean or cloud execution.

Reader {SELF.name}, SHA256 {report['reader_sha256']}.
Receipt {rp.name}, SHA256 {rh}.

Acceptance stops at the quantified support implication. No outer context, PS, U or kernel theorem is asserted. No correction required. No dependent construction performed.
'''
np=H/'old-side-ps-support-alpha-independent-review.txt'
with np.open('x',encoding='utf-8')as f:f.write(note)
print(json.dumps({'status':report['status'],'seconds':report['seconds'],'negatives':len(neg),'review_sha256':hashlib.sha256(np.read_bytes()).hexdigest(),'receipt_sha256':rh,'reader_sha256':report['reader_sha256']},indent=2))
