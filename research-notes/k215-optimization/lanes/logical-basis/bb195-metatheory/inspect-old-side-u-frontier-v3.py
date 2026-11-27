"""Source-only current old-side U frontier; no native generation/replay."""
from pathlib import Path
from functools import lru_cache
from datetime import datetime,timezone
import json,hashlib,time
H=Path(__file__).resolve().parent;W=H.parents[2];E=W/'lanes/equality-seed/full-q-n-calculus';K=W/'lanes/k-schema/viable-alternative';START=time.monotonic()
p=H/'inspect-c1-u-remaining-assembly.py';pin='8f5ca5860b0024aa99453f704906be68ffce2cf26b3edc2cb10b7c78678cc5f1';assert hashlib.sha256(p.read_bytes()).hexdigest()==pin
text=p.read_text(encoding='utf-8-sig');assert text.count('\nreport=')==1;e={'__file__':str(p)};exec(compile(text.split('\nreport=')[0],str(p),'exec'),e)
ts=e['ts'];mk=e['mk'];it=e['it'];sub=e['sub'];fv=e['fv'];I=e['I'];Q=e['Q'];N=e['N'];F=e['F'];imp=e['imp'];both=e['both'];ad=e['ad'];ex=e['ex'];old1=e['old1'];old27=e['old27'];can27=e['can27'];target=e['target'];one=e['oldfields1'];two=e['oldfields27'];af=e['alpha_front']
assert one['binders']==two['binders']==[40,41,42,43]
PINS={'specialization':'aad3dff012c6e2880ed106a918fa395ba8803a1b587e8118b1d8851fae1213e6','c1_witness':'4ff4d4064fb41f21e6b4ca360881751c964aeec0e96ad37a9a7103c3f57c3c86','full_PS':'169a294e0ec32302322f9cae1193609045ec1b5d0ae048b99243b07cf30a57ad','P0':'869a75a3c4820ca04196b380feb810a6deb37e98f4a99a01f441ba10d6c4f12e','support_alpha':'046c784f64ea1e0c362c7caf1ff6dc7a427afb11ce5411a19cbbb9a8edc06f3b','ops':'6c1a1f09e6352562dd4fe34e6fc47e26871080eda845e45d440a05826a753f8a','free27_application':'42ff49e32c11a09e29d0916410d9d0b4c4973ee4e4c45b539450c164029e1ea9'}
FILES={'specialization':E/'native-whole-c2-u-specialization22-to27-linked-certificate.json','c1_witness':K/'native-c1-whole-witness-coordinate-certificate.json','full_PS':H/'native-old-side-full-ps-forward-linked-certificate.json','P0':H/'native-old-side-ps-p0-forward-linked-certificate.json','support_alpha':H/'native-old-side-ps-support-alpha-linked-certificate.json','ops':E/'native-gamma0-congruence-operations-certificate.json','free27_application':E/'native-whole-c2-u-free27-application-linked-certificate.json'}
def load(p,pin):
 raw=p.read_bytes();assert len(raw)<=3*1048576 and hashlib.sha256(raw).hexdigest()==pin;c=json.loads(raw);assert len(c['terms'])<=50000;return c
C={k:load(FILES[k],v)for k,v in PINS.items()}
pools={}
for key,c in C.items():
 pools[key]={}
 for j,row in enumerate(c['terms']):pools[key].setdefault(tuple(row),[]).append(j)
@lru_cache(None)
def ids_tuple(k,j):
 row=ts[j]
 if row[0]in('NUM','VAR'):return tuple(pools[k].get(row,[]))
 result=[]
 for a in ids_tuple(k,row[1]):
  for b in ids_tuple(k,row[2]):result.extend(pools[k].get((row[0],a,b),[]))
 return tuple(result)
def ids(k,j):return list(ids_tuple(k,j))
assert it(C['full_PS'],C['full_PS']['output'])==I(two['fields'][3],one['fields'][3])
assert it(C['free27_application'],C['free27_application']['output'])==I(old27,can27)
fields=[]
for k,name in enumerate(e['fieldnames']):
 a,b=one['fields'][k],two['fields'][k]
 fields.append({'field':name,'C1_ids':ids('c1_witness',a),'specialized_C2_ids':ids('specialization',b),'literally_equal':a==b,'free_C1':sorted(fv(a)),'free_C2':sorted(fv(b)),'required_direction':'specialized_C2_to_C1'if k<4 else'C1_to_specialized_C2'})
assert [i for i,r in enumerate(fields)if not r['literally_equal']]==[3,7]
def pp(j):
 r=ts[ts[j][1]][1];dr,b=ad(j,r);s=ts[ts[b][1]][1];ds,b=ad(b,s);well,b=imp(b);subset,p0=imp(b)
 return r,s,dr,ds,well,subset,p0
def clauses(j):
 out=[]
 for _ in range(10):a,j=both(j);out.append(a)
 return out+[j]
ps1,ps2=one['fields'][3],two['fields'][3];pt1,pt2=one['fields'][7],two['fields'][7]
a,b=pp(pt1),pp(pt2);s1,s2=pp(ps1),pp(ps2)
cl1,cl2=clauses(a[-1]),clauses(b[-1])
# Source-only comparisons: these do not constitute native arrows.
outdetails={'C1_binders':list(a[:2]),'specialized_C2_binders':list(b[:2]),'C1_P0_ids':ids('c1_witness',a[-1]),'specialized_C2_P0_ids':ids('specialization',b[-1]),'C1_free':sorted(fv(pt1)),'specialized_C2_free':sorted(fv(pt2)),'clause_pairs':[{'index':i,'C1_ids':ids('c1_witness',x),'specialized_C2_ids':ids('specialization',y),'literal_equal':x==y,'source_alpha_analysis':af(x,y)}for i,(x,y)in enumerate(zip(cl1,cl2))],'shifted_input_identity':{'C1_PS40_to42_equals_C1_PT':sub(ps1,40,42)==pt1,'C2_PS40_to42_equals_C2_PT':sub(ps2,40,42)==pt2}}
# Identify a bound-coordinate normalization for output P0 relative to the completed input matrices.
for label,source,dest in [('C1',s1[-1],a[-1]),('specialized_C2',s2[-1],b[-1])]:
 outdetails[label+'_input_P0_coordinate_identity']={'from':s1[0]if label=='C1'else s2[0],'to':a[0]if label=='C1'else b[0],'equal':sub(source,s1[0]if label=='C1'else s2[0],a[0]if label=='C1'else b[0])==dest}
# Index earlier proof conclusions only, without replay or treating a match as a theorem.
search=[]
for stem in('0-1','2-3','4','5','6-7','8-9','10'):
 p=H/('native-old-side-ps-gamma'+stem+'-forward-certificate.json');raw=p.read_bytes();assert len(raw)<3*1048576;c=json.loads(raw);assert len(c['terms'])<50000
 # Use each certificate's own compact pool, avoiding aggregate native term retention.
 root=c['templates'][-1];search.append({'file':str(p.relative_to(W)),'sha256':hashlib.sha256(raw).hexdigest(),'roots':c['roots'],'reverse_exports_named':[x for x in c['roots']if 'Reverse'in x or 'C1To'in x]})
# Actual currently accepted input-P endpoint; no kernel/native replay in this intake.
review=K/'old-side-full-ps-independent-review.txt';receipt=K/'old-side-full-ps-independent-check.json'
assert hashlib.sha256(review.read_bytes()).hexdigest()=='9af4497585d21bee5d05029616ea9684cce2aaa4221fb1feedbb2f9eff13f019'
rr=json.loads(receipt.read_bytes());assert rr['certificate_sha256']==PINS['full_PS']
remote=W/'lanes/champion-lean-build/native49-whole-u-free27-application-independent-check.json';ar=json.loads(remote.read_bytes());assert ar['certificate_sha256']==PINS['free27_application']and ar['status']=='INDEPENDENT_WHOLE_U_FREE27_APPLICATION_REMOTE_FULL_REPLAY_PASS'
# Recover concrete immediate implication around P(S), retaining each output unchanged.
input_stage=I(I(ps1,one['output']),I(ps2,one['output']))
assert fv(input_stage)=={1,27,40}
expected_literals={'input_source_PS':ids('specialization',ps2),'input_target_PS':ids('c1_witness',ps1),'input_consumer_antecedent':ids('c1_witness',I(ps1,one['output'])),'input_consumer_consequent_existing_source_ids':ids('specialization',I(ps2,one['output'])),'output_source_PT':ids('c1_witness',pt1),'output_target_PT':ids('specialization',pt2),'C1_U':ids('c1_witness',old1),'specialized_C2_U':ids('specialization',old27)}
assert len(ts)<50000 and time.monotonic()-START<25
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'SOURCE_ONLY_CURRENT_OLD_SIDE_U_INTAKE_NOT_PROOF','reader_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'source_reader_sha256':pin,'parent_pins':PINS,'parent_files':{k:str(p.relative_to(W)).replace('\\','/')for k,p in FILES.items()},'fields':fields,'exact_positions':expected_literals,'outer_roles':[40,41,42,43],'all_U_free':[1,27],'completed_PS':{'certificate':PINS['full_PS'],'review':hashlib.sha256(review.read_bytes()).hexdigest(),'receipt':hashlib.sha256(receipt.read_bytes()).hexdigest()},'free27_application':{'certificate':PINS['free27_application'],'remote_receipt':hashlib.sha256(remote.read_bytes()).hexdigest()},'output_PT':outdetails,'old_input_clause_exports':search,'terms':len(ts),'seconds':time.monotonic()-START,'scope':'Source-only update. FullPS is accepted; opposite outputPT comparison and enclosing old-side U assembly remain unproved by this intake. No native generation/replay, no C3 advancement, no cloud/Lean.'}
out=H/'old-side-u-current-source-intake-v3.json';raw=(json.dumps(report,indent=2)+'\n').encode();assert len(raw)<3*1048576
with out.open('xb')as f:f.write(raw)
print(json.dumps({'manifest_sha256':hashlib.sha256(raw).hexdigest(),'exact_positions':expected_literals,'fields':fields,'output_PT':outdetails,'terms':len(ts),'seconds':report['seconds']},indent=2))
