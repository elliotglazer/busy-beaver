"""Independent whole shallow P proof, replaying its complete P0 dependency once."""
from pathlib import Path
from functools import lru_cache
from datetime import datetime,timezone
import ast,copy,hashlib,json,time
OWN=Path(__file__).resolve().parent;CHECKER=Path(__file__).resolve()
ref=OWN/'check-shallow-p0-assembly-independent.py';LEAF_CHECKER_PIN='7f6494702324f71a24a30fbf23c1fc5b45eb974417f41c1182d3d88683b1a104'
assert hashlib.sha256(ref.read_bytes()).hexdigest()==LEAF_CHECKER_PIN
# Execute accepted independent positive replay only; no leaf negative suites or writes.
e={'__file__':str(ref)};exec(compile(ref.read_text().split('\nnegative=[]')[0],str(ref),'exec'),e)
globals().update({k:v for k,v in e.items()if k not in('__file__','__builtins__','OWN','CHECKER')})
CPIN='e6fe1ab797285e1019c49ab4f581d12ee6e4df23534232e02f88f17b3208d19d';C=load(E/'native-c2-whole-p-linked-certificate.json',CPIN)
NPIN='f14d9ef7412d9f1279bc5fa8bb7faf5a774256c055615f95082bf71496636297';assert hashlib.sha256((E/'native-c2-whole-p-linked-proof.txt').read_bytes()).hexdigest()==NPIN
spec={
'outer':(E/'native-c2-whole-p-both-outer-certificate.json','a253d7f2ea526294fe87cf1fb8c02f41e3e965518c8f4e6a45020c3355a920b9'),
'well':(QDIR/'native-u-input-well24support25-certificate.json','516eda7541ff4751c5f7db988c6ca1a2f28b13edd940b861502d410e5bb2bf71'),
'subset':(E/'native-actual-c2-p-subset-conversion-certificate.json','7469577da4bb669742505b042982ba9d4cba970aac7334b13b2d93c6a0104a23'),
'domains':(QDIR/'native-domain-probe-schema-certificate.json','c4fbb57fa9b71ffa67c8c3b942244719b98b399e94402b8232c924db84950089'),
'ops':(E/'native-gamma0-congruence-operations-certificate.json','6c1a1f09e6352562dd4fe34e6fc47e26871080eda845e45d440a05826a753f8a')}
ps={alias:native(path,pin)for alias,(path,pin)in spec.items()};OC=load(*spec['outer']);ocm=canon(OC['terms'])
assert OC['templates'][:97]==P['templates']and OC['terms'][:len(P['terms'])]==P['terms']and OC['parent_certificate_sha256']==PP and OC['whole_witness_sha256']==OP
assert len(OC['templates'])==98 and OC['roots']==['c2WholePBothOuter17_20To24_25']
last=OC['templates'][-1];assert len(last['proof'])==18324 and len(last['disequalities'])==121 and not last['parameters']and not last['guards']
for x,y in last['disequalities']:assert OC['terms'][x][0]==OC['terms'][y][0]=='NUM'and OC['terms'][x][1]!=OC['terms'][y][1]
assert ct[op][:2]==('Q',num(17));firstbody,firstcaps=safe(ct[op][2],17,24);first=q(24,firstbody)
d24,q20=allguard(first,24);assert ct[q20][:2]==('Q',num(20));secondbody,secondcaps=safe(ct[q20][2],20,25);middle=q(24,i(d24,q(25,secondbody)))
assert {k:ocm[v]for k,v in OC['definitions'].items()}=={'OriginalP7415':op,'FirstOuter24P':first,'OuterAlignedOldP24_25':middle,'CommonCaptureSafeP0':common}
assert fv(first)==fv(middle)==fv(op)==fv(np)=={1,22}
assert apply(ps['outer'],'c2WholePBothOuter17_20To24_25',[])==i(op,middle)
a=pfields(middle,[24,25]);b=pfields(np,[24,25]);oldparts=a[0]+list(a[1:]);newparts=b[0]+list(b[1:]);assert oldparts[-1]==common and newparts[-1]==np0
assert newparts[2:4]==[sm[9788],sm[10738]]
assert safe(common,20,25)[0]==common and 20 not in fv(common)
guards=[('domains','domain24_toFixed'),('domains','domain25_toFixed'),('well','actual9788ToOldWell24Support25'),('subset','actualC2PSubsetToOldAlignedSubset')]
for k,(alias,name)in enumerate(guards):assert apply(ps[alias],name,[])==i(newparts[k],oldparts[k])
expectedpins={k:v['pin']for k,v in ps.items()};expectedpins['p0']=APIN
expecteddefs={'OriginalP7415':op,'OuterAlignedOldP24_25':middle,'ActualP11490':np}

def whole(c):
 assert c['format']=='concrete-c2-whole-p-linked-v1'and c['parent_pins']==expectedpins
 assert c['source_pins']=={'whole_witness':OP,'full_x0':SP}and c['p0_checker_source_sha256']=='7bb66eafd171daa025e707e522b8c7d651d423c786afb4a902eab96cc9648f1d'
 cm=canon(c['terms']);defs=c['definitions'];assert {k:cm[defs[k]]for k in expecteddefs}==expecteddefs
 assert [cm[x]for x in defs['old_guard_fields']]==oldparts and [cm[x]for x in defs['actual_guard_fields']]==newparts
 ds=[];imports=0;gens=[];calls=[]
 for n,row in enumerate(c['proof']):
  rule=row['rule']
  if rule=='CALL':f=apply(ps[row['parent']],row['export'],[cm[x]for x in row['args']]);calls.append((row['parent'],row['export']))
  elif rule=='IMPORT_CHECKED_P0':imports+=1;f=i(common,np0)
  elif rule=='GEN':
   x,p=row['args'];assert 0<=p<n and ct[cm[x]][0]=='NUM';f=mk('Q',cm[x],ds[p]);gens.append(ct[cm[x]][1])
  else:
   assert rule=='MP';p,q=row['args'];assert 0<=p<n and 0<=q<n;t=ct[ds[p]];assert t[:2]==('I',ds[q]);f=t[2]
  assert f==cm[row['formula']];ds.append(f)
 assert len(ds)==27 and c['endpoint']==26 and ds[26]==cm[c['output']]==i(op,np)and imports==1 and gens==[25,24]
 for guard in guards:assert calls.count(guard)==1
 assert calls.count(('outer','c2WholePBothOuter17_20To24_25'))==1
 return ds[-1]
whole(C)
negative=[]
def reject(c,label,check):
 assert time.monotonic()-START<25
 try:check(c)
 except(AssertionError,KeyError,IndexError,TypeError,ValueError):negative.append(label)
 else:raise AssertionError(('corruption accepted',label))
# Only the newly introduced Alpha proof and new assembly are challenged.
for pair in((17,24),(20,25),(24,101)):
 c=copy.deepcopy(OC);s=c['templates'][-1];j=next(j for j,(x,y)in enumerate(s['disequalities'])if {c['terms'][x][1],c['terms'][y][1]}==set(pair));del s['disequalities'][j];reject(c,'outer_missing_guard_'+str(pair),replay)
for mode in('outer_HYP','outer_selfMP'):
 c=copy.deepcopy(OC);s=c['templates'][-1]
 if mode=='outer_HYP':s['proof'][0]['rule']='HYP'
 else:j,r=next((j,r)for j,r in enumerate(s['proof'])if r['rule']=='MP');r['args'][0]=j
 reject(c,mode,replay)
for mode in('forged_p0','HYP','reverse','unpaid_outer','U_target','well_variance','subset_false','GEN_forward','GEN_wrong_binder','MP_forward','wrong_final_premise','P0_omitted'):
 c=copy.deepcopy(C);ts=c['terms'];pool2={tuple(t):j for j,t in enumerate(ts)}
 @lru_cache(None)
 def put(j):
  t=ct[j];u=t if t[0]in('NUM','VAR')else(t[0],put(t[1]),put(t[2]))
  if u not in pool2:pool2[u]=len(ts);ts.append(list(u))
  return pool2[u]
 if mode=='forged_p0':c['parent_pins']['p0']='0'*64
 elif mode=='HYP':c['proof'][0]['rule']='HYP'
 elif mode in('reverse','U_target'):f=i(np,op)if mode=='reverse'else i(op,sm[13199]);c['output']=put(f);c['proof'][-1]['formula']=c['output']
 elif mode=='unpaid_outer':c['definitions']['OuterAlignedOldP24_25']=put(op)
 elif mode=='well_variance':next(r for r in c['proof']if r.get('parent')=='well')['export']='oldWell24Support25ToActual9788'
 elif mode=='subset_false':next(r for r in c['proof']if r.get('parent')=='subset')['formula']=put(num(1))
 elif mode=='GEN_forward':next(r for r in c['proof']if r['rule']=='GEN')['args'][1]=27
 elif mode=='GEN_wrong_binder':next(r for r in c['proof']if r['rule']=='GEN')['args'][0]=put(num(24))
 elif mode=='MP_forward':next(r for r in c['proof']if r['rule']=='MP')['args'][0]=27
 elif mode=='wrong_final_premise':c['proof'][-1]['args'][1]=0
 else:next(r for r in c['proof']if r['rule']=='IMPORT_CHECKED_P0')['rule']='AXIOM'
 reject(c,mode,whole)
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'INDEPENDENT_SHALLOW_WHOLE_P_PASS','checker_sha256':hashlib.sha256(CHECKER.read_bytes()).hexdigest(),'certificate_sha256':CPIN,'note_sha256':NPIN,'p0_checker_sha256':LEAF_CHECKER_PIN,'p0_certificate_sha256':APIN,'outer_certificate_sha256':spec['outer'][1],'source_sha256':SP,'old_witness_sha256':OP,'literal_P_source_target':[7415,11490],'free_labels':[1,22],'paid_outer_binders':[[17,24],[20,25]],'inner_p0_capture':[24,101],'new_outer_rows':18324,'new_outer_literal_guards':121,'exact_contravariant_guards':['D24','D25','Well9788','Subset10738'],'unique_native_parents':len(parentstats),'child_link_rows':1410,'p0_assembly_rows':102,'whole_p_rows':27,'native_parent_pins':parentstats,'negative_controls':negative,'seconds':time.monotonic()-START,'scope':'Literal shallow whole-witness P7415 implies canonical P11490 by native finite proofs. No generic P-scope substitution, deep PS/PT/U, C1, whole C2, resource theorem or Lean kernel claim.'}
assert report['seconds']<25
raw=(json.dumps(report,indent=2)+'\n').encode();assert len(raw)<3*1048576
with(OWN/'shallow-whole-p-independent-check.json').open('xb')as f:f.write(raw)
print(json.dumps({k:v for k,v in report.items()if k!='native_parent_pins'},indent=2))
