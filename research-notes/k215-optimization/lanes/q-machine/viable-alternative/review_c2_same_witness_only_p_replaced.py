"""Independent exact-source and finite-parent review of the C2 P-only replacement."""
from pathlib import Path
from functools import lru_cache
from collections import Counter
from datetime import datetime, timezone
import copy, hashlib, json, time
START=time.monotonic()
OWN=Path(__file__).resolve().parent
W=OWN.parents[2]
KL=W/'lanes/k214-lean'
M=W/'lanes/logical-basis/bb195-metatheory'
K=W/'lanes/k-schema/viable-alternative'
E=W/'lanes/equality-seed/full-q-n-calculus'
CP='a93a96398a7a1af2427e3f12821b8ba9b42c0b1b97452c96ea30ced5857f9090'
WP='e6fe1ab797285e1019c49ab4f581d12ee6e4df23534232e02f88f17b3208d19d'
OP='ca1fa0f1cd297eeab4814eeeb9a2a0543fc9a48359e423737a4147c50411cbad'
SP='07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f'
RP='76a754d51f09ccd89e0bbc7f8717020a57a14721a41867446894feeeb167a492'
ARP='bc5e209ec3c4d016b91ce0e02ad5a6f19e0318f4b5e7f564422f33398ddf4c89'
OPS='6c1a1f09e6352562dd4fe34e6fc47e26871080eda845e45d440a05826a753f8a'
def read(path,pin=None):
 b=path.read_bytes();assert len(b)<=3*1048576
 if pin:assert hashlib.sha256(b).hexdigest()==pin
 return b
# This independently written reader replays all eleven P0 clauses, their native
# parents, the whole-P outer conversion and its 27-row link. No producer runs.
rp=KL/'check-shallow-whole-p-independent.py'
e={'__file__':str(rp)}
exec(compile(read(rp,RP).decode('utf-8-sig').split('\nnegative=[]')[0],str(rp),'exec'),e)
assert e['CPIN']==WP and e['OP']==OP and e['SP']==SP
ct=e['ct'];canon=e['canon'];mk=e['mk'];num=e['num'];I=e['i'];Q=e['q'];N=e['neg'];A=e['And'];fv=e['fv'];apply=e['apply'];conj=e['conj'];exbody=e['exists'];imp=e['imp']
O=e['O'];om=e['om'];sm=e['sm'];ops=e['ops']
oldP=om[7415];newP=sm[11490]
assert e['whole'](e['C'])==I(oldP,newP)
# Replay the actual source witness with ONLY the already-pinned R00 alias.
arp=M/'check-native-irreflexivity-r00.py';ar={'__file__':str(arp)}
exec(compile(read(arp,ARP).decode('utf-8-sig').split("p=H/'native-irreflexivity-r00-certificate.json'")[0],str(arp),'exec'),ar)
assert json.loads(read(K/'native-c2-whole-witness-coordinate-certificate.json',OP))==O
proved,_,_,_=ar['ns']['replay_alias'](O)
assert len(proved)==len(O['templates'])==140
aliases=[(s['name'],j)for s in O['templates']for j,r in enumerate(s['proof'])if r['rule']=='CODE_ALIAS_R00']
assert len(aliases)==1 and not any(r['rule']in('HYP','SUBST')for s in O['templates']for r in s['proof'])
ws={'terms':O['terms'],'schemas':{s['name']:{k:v for k,v in s.items()if k!='proof'}for s in O['templates']},'pin':OP}
root='c2Coordinates_emptySourceHasTypedUConstantMapWitnessFixed'
source=apply(ws,root,[]);premise,oldout=imp(source)
assert source==om[32434] and premise==om[30834] and oldout==om[32259]
# Extract the source, including its actual grouping; do not use packet definitions.
d22,inner=conj(exbody(oldout,22));supportbody=exbody(inner,23)
bundle,graphs=conj(supportbody)
fields=[];tail=bundle
for _ in range(6):head,tail=conj(tail);fields.append(head)
fields.append(tail)
d23,well,paidoldP,oldU,cls,empty,noapp=fields
fun,const=conj(graphs)
assert paidoldP==oldP and oldU==om[18676] and oldU!=sm[13199]
assert fv(oldP)==fv(newP)==fv(oldU)=={1,22}
def right_and(xs):
 ans=xs[-1]
 for v in reversed(xs[:-1]):ans=A(v,ans)
 return ans
def exists(x,f):return N(Q(x,N(f)))
newfields=fields.copy();newfields[2]=newP
newbundle=right_and(newfields);newbody=A(newbundle,graphs)
newout=exists(22,A(d22,exists(23,newbody)));expected=I(premise,newout)
@lru_cache(None)
def replacement(j):
 if j==oldP:return newP,1
 t=ct[j]
 if t[0]in('NUM','R'):return j,0
 if t[0]=='Q':a,n=replacement(t[2]);return mk('Q',t[1],a),n
 assert t[0]=='I';a,n=replacement(t[1]);b,m=replacement(t[2]);return I(a,b),n+m
assert replacement(source)==(expected,1) and replacement(oldout)==(newout,1)
assert fv(expected)==fv(source)=={1,17,19,20}
sourceids={'Domain22':6544,'Domain23':6548,'Well22Support23':6563,'OldP22':7415,'RetainedOldU22':18676,'Class22':28953,'EmptyClass22':30152,'NoApp22':7464,'Fun22':30939,'Constant22':31246,'NewP22':11490}
actualfields={'Domain22':d22,'Domain23':d23,'Well22Support23':well,'OldP22':oldP,'NewP22':newP,'RetainedOldU22':oldU,'Class22':cls,'EmptyClass22':empty,'NoApp22':noapp,'Fun22':fun,'Constant22':const}
for k,j in sourceids.items():assert actualfields[k]==(sm[j]if k=='NewP22'else om[j])
expecteddefs={'OriginalPremise':premise,'OriginalSameWitness':oldout,'PReplacedSameWitness':newout,'OriginalSupportBody23':supportbody,'PReplacedSupportBody23':newbody,**actualfields,'UnprovedCanonicalU13199':sm[13199]}
pins={'witness':OP,'whole_p':WP,'ops':OPS}
C=json.loads(read(KL/'native-c2-same-witness-only-p-replaced-linked-certificate.json',CP))
def verify(c):
 assert c['format']=='native-c2-same-witness-only-p-replaced-linked-v1'
 assert c['parent_pins']==pins and c['source_pins']=={'whole_witness':OP,'full_x0':SP}
 assert c['source_fields']==sourceids and c['witness_binders']==[22,23] and c['changed_fields']==['P']
 assert len(c['terms'])<=50000 and len(c['proof'])==68
 cm=canon(c['terms']);assert {k:cm[v]for k,v in c['definitions'].items()}==expecteddefs
 ds=[];imports=0;witnesscalls=0;gens=[];counts=Counter()
 for j,r in enumerate(c['proof']):
  rule=r['rule'];counts[rule]+=1
  if rule=='CALL':
   if r['parent']=='ops':p=ops
   else:assert r['parent']=='witness' and r['export']==root;p=ws;witnesscalls+=1
   f=apply(p,r['export'],[cm[x]for x in r['args']])
  elif rule=='IMPORT_CHECKED_WHOLE_P':
   assert set(r)=={'rule','formula'};imports+=1;f=I(oldP,newP)
  elif rule=='MP':
   a,b=r['args'];assert 0<=a<j and 0<=b<j
   antecedent,f=imp(ds[a]);assert antecedent==ds[b]
  else:
   assert rule=='GEN';x,p=r['args'];assert 0<=p<j and ct[cm[x]][0]=='NUM'
   f=mk('Q',cm[x],ds[p]);gens.append((j,ct[cm[x]][1]))
  assert cm[r['formula']]==f;ds.append(f)
 assert imports==witnesscalls==1 and gens==[(40,23),(58,22)]
 assert c['endpoint']==67 and ds[67]==cm[c['output']]==expected
 return counts
counts=verify(C)
negative=[]
def reject(label,mut):
 assert time.monotonic()-START<25
 c=copy.deepcopy(C);mut(c)
 try:verify(c)
 except(AssertionError,IndexError,KeyError,TypeError,ValueError):negative.append(label)
 else:raise AssertionError(('accepted corrupt packet',label))
def put(c,j):
 ts=c['terms'];index={tuple(t):k for k,t in enumerate(ts)}
 @lru_cache(None)
 def add(v):
  t=ct[v];u=t if t[0]=='NUM'else(t[0],add(t[1]),add(t[2]))
  if u not in index:index[u]=len(ts);ts.append(list(u))
  return index[u]
 return add(j)
def wrong_result(c,f):c['output']=put(c,f);c['proof'][-1]['formula']=c['output']
reject('forged_whole_P_pin',lambda c:c['parent_pins'].__setitem__('whole_p','0'*64))
reject('forged_witness_pin',lambda c:c['parent_pins'].__setitem__('witness','0'*64))
reject('hypothesis_in_place_of_paid_P',lambda c:next(r for r in c['proof']if r['rule']=='IMPORT_CHECKED_WHOLE_P').__setitem__('rule','HYP'))
reject('new_alias_in_place_of_paid_P',lambda c:next(r for r in c['proof']if r['rule']=='IMPORT_CHECKED_WHOLE_P').__setitem__('rule','CODE_ALIAS_R00'))
reject('circular_import_payload',lambda c:next(r for r in c['proof']if r['rule']=='IMPORT_CHECKED_WHOLE_P').__setitem__('args',[67]))
reject('wrong_witness_export',lambda c:next(r for r in c['proof']if r.get('parent')=='witness').__setitem__('export','unproved_canonical_C2'))
mp=next(j for j,r in enumerate(C['proof'])if r['rule']=='MP')
reject('self_MP',lambda c:c['proof'][mp]['args'].__setitem__(0,mp))
for j,label in((40,22),(58,23)):
 reject('wrong_GEN_binder_'+str(j),lambda c,j=j,label=label:c['proof'][j]['args'].__setitem__(0,put(c,num(label))))
reject('forward_GEN',lambda c:c['proof'][40]['args'].__setitem__(1,40))
reject('scope_metadata_27_28',lambda c:c.__setitem__('witness_binders',[27,28]))
reject('canonical_U_definition',lambda c:c['definitions'].__setitem__('RetainedOldU22',c['definitions']['UnprovedCanonicalU13199']))
badfields=newfields.copy();badfields[3]=sm[13199]
badout=exists(22,A(d22,exists(23,A(right_and(badfields),graphs))))
reject('actual_canonical_U_overclaim',lambda c:wrong_result(c,I(premise,badout)))
reject('actual_graph_fields_dropped',lambda c:wrong_result(c,I(premise,exists(22,A(d22,exists(23,newbundle))))))
reject('actual_original_premise_dropped',lambda c:wrong_result(c,newout))
reject('actual_P_not_replaced',lambda c:wrong_result(c,source))
reject('actual_output_reversed',lambda c:wrong_result(c,I(newout,premise)))
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'INDEPENDENT_C2_SAME_WITNESS_ONLY_P_REPLACED_PASS','checker_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'certificate_sha256':CP,'note_sha256':hashlib.sha256(read(KL/'native-c2-same-witness-only-p-replaced-proof.txt')).hexdigest(),'whole_P_reader_sha256':RP,'R00_reader_sha256':ARP,'parent_pins':pins,'source_sha256':SP,'whole_P_unique_strict_native_parents':len(e['parentstats']),'native_parent_records':e['parentstats'],'witness_native_templates':len(proved),'inherited_aliases':aliases,'new_aliases':0,'source_premise':30834,'source_output':32259,'original_root':32434,'source_fields':sourceids,'same_witness_binders':[22,23],'changed_occurrences':1,'free_labels':sorted(fv(expected)),'link_rows':68,'link_counts':dict(counts),'GEN_rows':[[40,23],[58,22]],'negative_controls':negative,'seconds':time.monotonic()-START,'limits':{'seconds':25,'input_bytes':3*1048576,'term_nodes':50000},'scope':'Exact original C2 witness theorem with only P7415 changed to canonical P11490 under the same Ex22/Ex23. Literal U18676 and all other fields retained. Native finite linked proof, not U13199/full canonical C2, internal arithmetic growth, or Lean/MM0 kernel closure.'}
assert report['seconds']<25
raw=(json.dumps(report,indent=2)+'\n').encode();assert len(raw)<=3*1048576
with(OWN/'c2-same-witness-only-p-replaced-independent-check.json').open('xb')as f:f.write(raw)
print(json.dumps({k:v for k,v in report.items()if k!='native_parent_records'},indent=2))
