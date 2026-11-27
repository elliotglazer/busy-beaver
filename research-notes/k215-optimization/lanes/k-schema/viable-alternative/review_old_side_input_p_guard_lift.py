"""Independent exact-source/native review of the input-PS mixed-U lift."""
from pathlib import Path
from functools import lru_cache
from datetime import datetime, timezone
import copy, hashlib, json, time, threading, os
SELF=Path(__file__).resolve(); H=SELF.parent; W=H.parents[2]
M=W/'lanes/logical-basis/bb195-metatheory'; E=W/'lanes/equality-seed/full-q-n-calculus'
START=time.monotonic(); LIMIT=25
watchdog=threading.Timer(24.5,lambda:os._exit(124));watchdog.daemon=True;watchdog.start()
CP='f531429e0264bc119ca3b69f70b2443da4d969cc025d1a68903cf282bfd1539f'
PS='169a294e0ec32302322f9cae1193609045ec1b5d0ae048b99243b07cf30a57ad'
OP='6c1a1f09e6352562dd4fe34e6fc47e26871080eda845e45d440a05826a753f8a'
RP='0b0c28ba06a32ef37270a54f51790dcd24881fad8c88fb88449a4ec3fe40f62e'
RV='9af4497585d21bee5d05029616ea9684cce2aaa4221fb1feedbb2f9eff13f019'
RC='709d6e1464c94d118ea73177d58022fe2dfdd1359c847dfd22176413174b5fac'
inputs={}
def read(path,pin):
 b=path.read_bytes();assert len(b)<3*1048576 and hashlib.sha256(b).hexdigest()==pin
 inputs[str(path.relative_to(W)).replace('\\','/')]={'sha256':pin,'bytes':len(b)};return b
C=json.loads(read(M/'native-old-side-input-p-guard-lift-linked-certificate.json',CP))
read(M/'native-old-side-input-p-guard-lift-proof.txt','165f4196e54442e2cfa0af50864ec216fe1aa0bb0ac9053792b5eecac40bd71f')
read(M/'build-native-old-side-input-p-guard-lift.py','1fabf8bc4dc92ed1f30d1aa9769151d53af4fc0422e43cee77b14c08326eeff8')
read(M/'native-old-side-input-p-guard-lift-check.json','185deb1452b85f3fff3f081dfb3065a2fa82e745b60baa97a5c9f652603c6326')
read(H/'old-side-full-ps-independent-review.txt',RV);read(H/'old-side-full-ps-independent-check.json',RC)
# Actual independent positive proof replay, not the producer and not a receipt import.
rp=H/'review_old_side_full_ps_v2.py';txt=read(rp,RP).decode('utf-8-sig');mark='out,gens=check(C);neg=[]';assert txt.count(mark)==1
e={'__file__':str(rp)};exec(compile(txt.split(mark)[0]+'out,gens=check(C)\n',str(rp),'exec'),e)
assert e['CP']==PS;phase_native=time.monotonic()-START
p=e['p'];a=e['a'];t=e['t'];node=e['node'];I=e['I'];Q=e['Q'];N=e['N'];F=e['F'];parts=e['parts'];imp=e['imp'];fv=e['fv'];native=e['native']
ad=p['allD'];exd=p['exD'];both=p['both'];wi=p['wi'];si=p['si']
# old1 was walked from the actual complete C1 Ex27/Ex28 witness; old2 from
# the actual specialized implication. Recover fields without trusting packet definitions.
O1=p['old1'];O27=p['old2'];assert O1==wi(18676) and O27==si(4047)
def dissect(j):
 d40,b=ad(j,40);d41,b=ad(b,41);well,b=parts(b);ps,ex=parts(b)
 dr,b=exd(ex,42);ds,b=exd(b,43);ow,b=both(b);pt,un=both(b)
 return d40,d41,well,ps,ex,(dr,ds,ow,pt,un)
x=dissect(O1);y=dissect(O27)
d40,d41,well,ps1,E1,f1=x;_,_,_,ps2,E2,f2=y
assert x[:3]==y[:3] and (ps2,ps1)==(e['pss'],e['pst'])
assert x[:5]==tuple(wi(j) for j in [7627,7630,7642,7436,13085])
assert y[:5]==tuple(si(j) for j in [6,10,167,1071,4041])
assert f1==tuple(wi(j) for j in [12592,7654,12599,7457,12608])
assert f2==tuple(si(j) for j in [1075,1079,1094,1111,4023])
assert all(f1[j]==f2[j] for j in [0,1,2,4]) and f1[3]!=f2[3]
assert fv(E1)=={1,27,40};assert fv(ps1)==fv(ps2)=={1,40}
# The input domains/Well and original output domains/Well are checked as expanded formulas.
ops=e['on']['Ops']({'terms':[list(z) for z in t]})
for z,d in [(40,d40),(41,d41),(42,f1[0]),(43,f1[1])]:ops.dom(d,z);assert ops.q(d)[0]==2
ops.well(well,40,41,100);ops.well(f1[2],42,43,100)
def wrap(ps,ex):return Q(40,I(d40,Q(41,I(d41,I(well,I(ps,ex))))))
MIX=wrap(ps2,E1);assert O1==wrap(ps1,E1) and O27==wrap(ps2,E2) and MIX!=O27
assert fv(O1)==fv(O27)==fv(MIX)=={1,27}
GOAL=I(O1,MIX);PA=e['out'][-1];assert PA==I(ps2,ps1)
DEFS={'C1OldU18676':O1,'MixedUInputPChanged':MIX,'SpecializedC2OldU4047_NotClaimed':O27,'C1FixedExistentialOutput13085':E1,'SpecializedC2ExistentialOutput4041_NotUsed':E2,'SourcePS1071':ps2,'C1PS7436':ps1,'D40':d40,'D41':d41,'Well40_41':well,'C1OutputPT7457':f1[3],'SpecializedC2OutputPT1111_NotUsed':f2[3],'D42':f1[0],'D43':f1[1],'Well42_43':f1[2],'RetainedUnion':f1[4]}
PINS={'full_PS':PS,'ops':OP}
READER={'path':'lanes/k-schema/viable-alternative/review_old_side_full_ps_v2.py','sha256':RP}
GATE={'reader':RP,'review':RV,'receipt':RC}
SOURCE={'specialization':p['SP'],'C1_witness':p['WP']}
POS={'C1_U':18676,'specialized_C2_U_not_claimed':4047,'C1_PS':7436,'specialized_C2_PS':1071,'fixed_C1_output':13085,'C1_PT_retained':7457,'specialized_PT_not_used':1111}
EXPECTED=[]
z1=I(ps1,E1);z2=I(ps2,E1)
EXPECTED.append((2,I(z1,z2)))
z1,z2=I(well,z1),I(well,z2);EXPECTED.append((6,I(z1,z2)))
z1,z2=I(d41,z1),I(d41,z2);EXPECTED.append((10,I(z1,z2)))
z1,z2=Q(41,z1),Q(41,z2);EXPECTED.append((13,I(z1,z2)))
z1,z2=I(d40,z1),I(d40,z2);EXPECTED.append((17,I(z1,z2)))
EXPECTED.append((20,GOAL))

def check(c):
 assert time.monotonic()-START<LIMIT and len(c['terms'])<50000
 assert c['format']=='exact-old-side-input-p-guard-lift-v1'
 assert c['parent_pins']==PINS and c['positive_reader']==READER and c['independent_review_gate']==GATE
 assert c['source_pins']==SOURCE and c['source_positions']==POS
 for j,r in enumerate(c['terms']):
  assert type(r)is list and r
  if r[0]=='NUM':assert len(r)==2 and type(r[1])is int and r[1]>=0
  else:assert len(r)==3 and r[0]in('I','Q','E','R') and all(type(k)is int and 0<=k<j for k in r[1:])
 ci=imp(c);assert {k:ci(v) for k,v in c['definitions'].items()}==DEFS
 done=[];gen=[];imports=[];calls=[]
 for j,r in enumerate(c['proof']):
  rule=r['rule'];args=r['args']
  if rule=='IMPORT_CHECKED_FULL_PS':assert args==[];formula=PA;imports.append(j)
  elif rule=='CALL':
   assert r['parent']=='ops' and r['export']in {'composition','k','nativeS','distribution'}
   formula=native(r['export'],[ci(k) for k in args]);calls.append(r['export'])
  elif rule=='MP':
   assert len(args)==2 and all(type(k)is int and 0<=k<j for k in args)
   lhs,formula=parts(done[args[0]]);assert lhs==done[args[1]]
  elif rule=='GEN':
   assert len(args)==2;z,k=args;assert type(k)is int and 0<=k<j
   label=ci(z);assert t[label][0]=='NUM';formula=node('Q',label,done[k]);gen.append((j,t[label][1],k))
  else:raise AssertionError(('unrecognized native/linked rule',rule))
  assert formula==ci(r['formula']);done.append(formula)
 assert len(done)==21 and imports==[0] and gen==[(11,41,10),(18,40,17)]
 assert calls==['composition','k','nativeS','k','nativeS','distribution','k','nativeS','distribution']
 for j,f in EXPECTED:assert done[j]==f
 assert c['endpoint']==20 and ci(c['output'])==done[-1]==GOAL
 return done,gen
out,gen=check(C);negative=[]
def put(c,j):
 pool={tuple(r):k for k,r in enumerate(c['terms'])}
 @lru_cache(None)
 def go(j):
  a=t[j];r=a if a[0]=='NUM'else(a[0],go(a[1]),go(a[2]))
  if r not in pool:pool[r]=len(c['terms']);c['terms'].append(list(r))
  return pool[r]
 return go(j)
def reject(label,edit):
 c=copy.deepcopy(C);edit(c)
 try:check(c)
 except(AssertionError,KeyError,IndexError,TypeError,ValueError):negative.append(label)
 else:raise AssertionError(('invalid consumer accepted',label))
for rule in ['REVIEW_PASS','HYP','SUBST']:reject('forbidden '+rule,lambda c,rule=rule:c['proof'][0].__setitem__('rule',rule))
reject('wrong actual fullPS parent',lambda c:c['parent_pins'].__setitem__('full_PS','0'*64))
reject('wrong operations parent',lambda c:c['parent_pins'].__setitem__('ops','0'*64))
reject('wrong whole source pin',lambda c:c['source_pins'].__setitem__('C1_witness','0'*64))
reject('wrong input PS occurrence',lambda c:c['source_positions'].__setitem__('C1_PS',7457))
reject('wrong source U',lambda c:c['definitions'].__setitem__('C1OldU18676',c['definitions']['SpecializedC2OldU4047_NotClaimed']))
reject('opposite imported PS direction',lambda c:c['proof'][0].__setitem__('formula',put(c,I(ps1,ps2))))
reject('wrong contravariant composition',lambda c:c['proof'][1]['args'].__setitem__(0,c['definitions']['C1PS7436']))
reject('changed Ex42/43 output',lambda c:c['proof'][1]['args'].__setitem__(2,c['definitions']['SpecializedC2ExistentialOutput4041_NotUsed']))
reject('output PT silently converted',lambda c:c['definitions'].__setitem__('C1OutputPT7457',c['definitions']['SpecializedC2OutputPT1111_NotUsed']))
reject('changed output support',lambda c:c['definitions'].__setitem__('D43',c['definitions']['D42']))
reject('changed input Well',lambda c:c['definitions'].__setitem__('Well40_41',c['definitions']['Well42_43']))
reject('dropped D41',lambda c:c['definitions'].__setitem__('MixedUInputPChanged',put(c,Q(40,I(d40,Q(41,I(well,I(ps2,E1))))))))
reject('dropped D40',lambda c:c['definitions'].__setitem__('MixedUInputPChanged',put(c,Q(40,Q(41,I(d41,I(well,I(ps2,E1))))))))
reject('future MP',lambda c:c['proof'][2]['args'].__setitem__(0,2))
reject('open GEN41',lambda c:c['proof'][11]['args'].__setitem__(1,11))
reject('wrong GEN41 label',lambda c:c['proof'][11]['args'].__setitem__(0,put(c,N(40))))
reject('wrong GEN40 label',lambda c:c['proof'][18]['args'].__setitem__(0,put(c,N(42))))
reject('unconditional mixed U',lambda c:c.__setitem__('output',c['definitions']['MixedUInputPChanged']))
reject('reverse U implication',lambda c:c.__setitem__('output',put(c,I(MIX,O1))))
reject('full U overclaim',lambda c:c.__setitem__('output',put(c,I(O1,O27))))
reject('consumer term forward reference',lambda c:c['terms'].__setitem__(0,['I',0,0]))
# Component and native negative controls actually enter the unchanged dependency readers.
bad=copy.deepcopy(e['C']);bad['proof'][24]['args'][1]=24
try:e['check'](bad)
except(AssertionError,KeyError,IndexError,TypeError,ValueError):negative.append('actual fullPS open GEN')
else:raise AssertionError('corrupt fullPS accepted')
bad=copy.deepcopy(p['C']);k=next(j for j,r in enumerate(bad['proof']) if r['rule']=='MP');bad['proof'][k]['args'][0]=k
try:p['check'](bad)
except(AssertionError,KeyError,IndexError,TypeError,ValueError):negative.append('actual P0 self MP')
else:raise AssertionError('corrupt P0 accepted')
for label,env,d,mode in [('native missing vacuity guard',a,a['libs']['source_vacuity'][0],'guard'),('native Gamma10 open HYP',p,p['libs'][p['PINS']['gamma10']['certificate_sha256']][0],'hyp')]:
 bad=copy.deepcopy(d);r=bad['templates'][-1]
 if mode=='guard':r['disequalities'].pop(20)
 else:r['proof'][0]['rule']='HYP'
 try:env['replay'](bad)
 except(AssertionError,KeyError,IndexError,TypeError,ValueError):negative.append(label)
 else:raise AssertionError(('native corruption accepted',label))
natives=p['native_checks']+a['native'];assert len({v['sha256'] for v in natives})==12
inputs.update(e['inputs'])
for v in natives:
 d=json.loads(read(W/v['path'],v['sha256']));assert len(d['terms'])<50000
assert len(t)<50000 and time.monotonic()-START<LIMIT
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'INDEPENDENT_EXACT_INPUT_PS_GUARD_LIFT_PASS','certificate_sha256':CP,'reader_sha256':hashlib.sha256(SELF.read_bytes()).hexdigest(),'source_pins':SOURCE,'source_positions':POS,'exact_free_labels':[1,27],'retained_existential_binders':[42,43],'retained_output':13085,'retained_PT':7457,'mixed_distinct_from_specialized_U':True,'native_unique_libraries':12,'native_parents':natives,'component_rows':[102,15,27],'new_rows':21,'closed_GENs':gen,'negative_controls':negative,'native_and_component_positive_seconds':phase_native,'seconds':time.monotonic()-START,'working_terms':len(t),'serialized_terms':len(C['terms']),'inputs':inputs,'scope':'Only C1U18676 to mixedU with PS7436 replaced by PS1071. Original existential output preserved. No reverse PT, complete U, X0 or kernel claim.'}
raw=(json.dumps(report,indent=2)+'\n').encode();target=H/'old-side-input-p-guard-lift-independent-check.json'
with target.open('xb') as f:f.write(raw)
watchdog.cancel()
print(json.dumps({k:v for k,v in report.items() if k not in ['inputs','native_parents']},indent=2))
