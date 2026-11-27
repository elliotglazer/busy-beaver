"""Independent shared shallow P0 intake and isolated Gamma10 Alpha audit."""
from pathlib import Path
from functools import lru_cache
from collections import Counter
from datetime import datetime,timezone
import ast,copy,hashlib,json,time
OWN=Path(__file__).resolve().parent;CHECKER=Path(__file__).resolve()
ref=OWN.parent/'logical-basis/bb195-metatheory/check-gamma0-shared-app-independent.py';REFPIN='1f7f211d29bdc9971e1f078cfb54e0f85a45f2db488cda7c979299d642bc8b38'
assert hashlib.sha256(ref.read_bytes()).hexdigest()==REFPIN
env={'__file__':str(ref)};exec(compile(ref.read_text().split('a=substitute_free(')[0],str(ref),'exec'),env)
globals().update({k:v for k,v in env.items()if k not in('__file__','__builtins__')})
QDIR=W/'lanes/q-machine/viable-alternative'
NP='e6eac67297221ab337706feb9c18cd88dbd9eac0e77eadc700e2c6b3b0bef6b6';assert hashlib.sha256((QDIR/'shallow-p0-common-intake-and-capture-audit.txt').read_bytes()).hexdigest()==NP
CP='4c4712dd260b15a78a61e1eddcb468a1510a15d1120370389eddd3dd6b4acb55';C=load(QDIR/'native-shallow-gamma10-prefreshening-certificate.json',CP);cm=canon(C['terms'])
assert C['templates'][:97]==P['templates']and C['terms'][:len(P['terms'])]==P['terms']and C['parent_certificate_sha256']==PP and C['whole_witness_sha256']==OP
assert C['source_pin']==P['source_pin']=='70cfd2c7fb18e49ac47d0e2ce9b578f4d3ef69943a8bad1efd72d167cea5ddfd'

def pfields(j,labels):
 ds=[]
 for x in labels:d,j=allguard(j,x);ds.append(d)
 well,j=imp(j);sub,p0=imp(j)
 return ds,well,sub,p0
oldfields=pfields(op,[17,20]);newfields=pfields(np,[24,25])
assert oldfields==([om[7413],om[7408]],om[7398],om[7403],om[7385])
assert newfields==([sm[34],sm[375]],sm[9788],sm[10738],sm[11484])
assert fv(op)==fv(np)=={1,22}
def clauses(j):
 xs=[]
 for _ in range(10):a,j=conj(j);xs.append(a)
 return xs+[j]
oldids=[6617,6649,6716,6756,6798,6875,6941,7015,7161,7244,7355]
newids=[10767,10799,10970,11010,11048,11082,11148,11188,11292,11398,11454]
og=clauses(op0);ng=clauses(np0);assert og==[om[x]for x in oldids]and ng==[sm[x]for x in newids]
@lru_cache(None)
def labels(j):
 t=ct[j]
 if t[0]=='NUM':assert t[1]==1;return frozenset()
 if t[0]=='R':return frozenset(ct[v][1]for v in t[1:])
 if t[0]=='I':return labels(t[1])|labels(t[2])
 assert t[0]=='Q';return labels(t[2])|{ct[t[1]][1]}
# Return a DAG and the number of capture events in its full syntactic traversal.
# Counts add even when two occurrences share a source node; no tree expansion.
@lru_cache(None)
def safe(j,x,y):
 t=ct[j]
 if x==y or x not in fv(j):return j,Counter()
 if t[0]=='R':return mk('R',*[num(y if ct[v][1]==x else ct[v][1])for v in t[1:]]),Counter()
 if t[0]=='I':
  a,ac=safe(t[1],x,y);b,bc=safe(t[2],x,y);return i(a,b),ac+bc
 assert t[0]=='Q';z=ct[t[1]][1];body=t[2]
 if z==x:return j,Counter()
 if z!=y:
  b,bc=safe(body,x,y);return q(z,b),bc
 fresh=1+max({x,y}|set(labels(body)));assert fresh not in labels(body)
 a,ac=safe(body,z,fresh);b,bc=safe(a,x,y)
 return q(fresh,b),ac+bc+Counter({(j,x,y,z,fresh):1})
common,caps=safe(op0,17,24);cg=clauses(common)
assert caps==Counter({(om[7355],17,24,24,101):1})
assert cg==[safe(g,17,24)[0]for g in og]
assert all(not safe(g,17,24)[1]for g in og[:10])
assert ct[og[10]]==('Q',num(24),om[7354])and max(labels(om[7354]))==100
fresh=q(101,safe(om[7354],24,101)[0]);assert not safe(om[7354],24,101)[1]
assert cg[10]==q(101,safe(safe(om[7354],24,101)[0],17,24)[0])
assert fv(fresh)==fv(og[10])=={1,17}and fv(cg[10])=={1,24}
assert db(fresh)==db(og[10])and 101 not in labels(og[10])
@lru_cache(None)
def naive(j,x,y):
 t=ct[j]
 if t[0]=='NUM':return j
 if t[0]=='R':return mk('R',*[num(y if ct[v][1]==x else ct[v][1])for v in t[1:]])
 if t[0]=='I':return i(naive(t[1],x,y),naive(t[2],x,y))
 return j if ct[t[1]][1]==x else mk('Q',t[1],naive(t[2],x,y))
bad=naive(og[10],17,24);assert bad!=cg[10]and fv(bad)=={1}
assert all(naive(g,17,24)==cg[k]for k,g in enumerate(og[:10]))
# Compare only exact endpoints of the previously accepted Gamma0..7 packets.
# Their parent proofs are not unnecessarily replayed as part of this intake audit.
pins=['fb09b3ea22f6d8a8e8b73d6bbead08884bf5acba3b10b64e29b0ca1cbb293993','a7f33bed4da7795c6462c7f8688c7ef69f54fe99806949ec736615b19592d874','bb24a65af218c6ed1f2dbeab83b2378558245ecb8c0d83c4b2430bafaac780f6','13a41a0ce77813b15e444d5e3121614e34864073dd839f9b5232c6e604cf5d70','e85502ee6631cb6d93b8d66fa309fc9f5aa14d3eb1a489a9dfe1877522da5440','3b3479b62d496c277258d19157f071986c900204a0199a33e486d35ab7bcc9e7','8b4ff2f143f333ef2afd5b3d0f43cdc86142dd36edddadf7b6149ba7dc442c6d','a32db873b96579e1cc5d49272016f7423c0ca8b2f629d02fc022968ece942691']
intake=[]
for k,pin in enumerate(pins):
 path=E/('native-actual-c2-p-gamma4-conversion-certificate.json'if k==4 else f'native-c2-gamma{k}-linked-certificate.json');c=load(path,pin);mp=canon(c['terms']);out=next(s['output']for s in c['templates']if s['name']==c['roots'][0])if k==4 else c['output']
 assert mp[out]==i(cg[k],ng[k]);intake.append({'index':k,'pin':pin,'input_actual_common_conjunct':True,'output_actual_literal_conjunct':True})
# Outer P source compatibility remains distinct from its unpaid native proof.
assert 24 not in fv(ct[op][2])-{17};first=q(24,safe(ct[op][2],17,24)[0]);d24,q20=allguard(first,24);assert ct[q20][:2]==('Q',num(20))
assert 25 not in fv(ct[q20][2])-{20};second=q(24,i(d24,q(25,safe(ct[q20][2],20,25)[0])))
aligned=pfields(second,[24,25]);assert aligned[3]==common and 20 not in fv(common)and safe(common,20,25)==(common,Counter())
assert aligned[1]==safe(safe(om[7398],17,24)[0],20,25)[0]and aligned[2]==safe(om[7403],17,24)[0]
guardspec=[(E/'native-actual-c2-p-subset-conversion-certificate.json','7469577da4bb669742505b042982ba9d4cba970aac7334b13b2d93c6a0104a23','actualC2PSubsetToOldAlignedSubset',newfields[2],aligned[2]),(QDIR/'native-u-input-well24support25-certificate.json','516eda7541ff4751c5f7db988c6ca1a2f28b13edd940b861502d410e5bb2bf71','actual9788ToOldWell24Support25',newfields[1],aligned[1])]
for path,pin,name,left,right in guardspec:
 c=load(path,pin);mp=canon(c['terms']);s=next(s for s in c['templates']if s['name']==name);assert mp[s['output']]==i(left,right)
ds=load(QDIR/'native-domain-probe-schema-certificate.json','c4fbb57fa9b71ffa67c8c3b942244719b98b399e94402b8232c924db84950089');dm=canon(ds['terms'])
for k,z in enumerate((24,25)):
 s=next(s for s in ds['templates']if s['name']==f'domain{z}_toFixed');assert dm[s['output']]==i(newfields[0][k],aligned[0][k])
# Exact standalone native freshening, still at free17.
assert len(C['templates'])==98 and C['roots']==['oldGamma10FreshenBinder24To101']
assert(C['old_source_clause'],C['old_source_body'],C['old_binder'],C['fresh_binder'])==(7355,7354,24,101)
assert {k:cm[v]for k,v in C['definitions'].items()}=={'OldGamma10':og[10],'PreFreshenedGamma10':fresh}
s=C['templates'][-1];assert not s['parameters']and not s['guards']and cm[s['output']]==i(og[10],fresh)and len(s['proof'])==2575 and len(s['disequalities'])==33
for x,y in s['disequalities']:assert C['terms'][x][0]==C['terms'][y][0]=='NUM'and C['terms'][x][1]!=C['terms'][y][1]
assert not any(r['rule']in('HYP','SUBST','CODE_ALIAS_R00')for sc in C['templates']for r in sc['proof'])
rp=H/'check-native-library-q218.py';RP='b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750';assert hashlib.sha256(rp.read_bytes()).hexdigest()==RP
br=W/'lanes/equality-seed/full-q-n-calculus/review_native_implication_transport.py';assert hashlib.sha256(br.read_bytes()).hexdigest()=='e5c1ef4a68cd35245203af5062dd8320c0f258728b2aeda5e680889bd71e934e'
body=[]
for st in ast.parse(rp.read_text()).body:
 if isinstance(st,ast.Assign)and isinstance(st.targets[0],ast.Tuple):break
 body.append(st)
e={'__file__':str(rp)};exec(compile(ast.Module(body=body,type_ignores=[]),str(rp),'exec'),e);replay=e['ns']['replay'];done,_,_,counts=replay(C);assert len(done)==98
negative=[]
def reject(c,label):
 assert time.monotonic()-START<25
 try:replay(c)
 except(AssertionError,KeyError,IndexError,TypeError,ValueError):negative.append(label)
 else:raise AssertionError(('corruption accepted',label))
for idx in(0,8,16,24,32):
 c=copy.deepcopy(C);del c['templates'][-1]['disequalities'][idx];reject(c,'guard_'+str(idx))
for mode in('reverse','drop_antecedent','captured_common_claim','full_common_claim','canonical_Gamma10_claim','HYP','SUBST','selfMP','forwardGEN','free17GEN','wrong_export','parent_corrupt'):
 c=copy.deepcopy(C);s=c['templates'][-1];ts=c['terms'];pool2={tuple(t):j for j,t in enumerate(ts)}
 def term(*t):
  if t not in pool2:pool2[t]=len(ts);ts.append(list(t))
  return pool2[t]
 @lru_cache(None)
 def put(j):
  t=ct[j];return term(*t)if t[0]in('NUM','VAR')else term(t[0],put(t[1]),put(t[2]))
 targets={'reverse':i(fresh,og[10]),'drop_antecedent':fresh,'captured_common_claim':i(og[10],bad),'full_common_claim':i(og[10],cg[10]),'canonical_Gamma10_claim':i(og[10],ng[10])}
 if mode in targets:s['output']=put(targets[mode]);s['proof'][s['endpoint']]['formula']=s['output']
 elif mode in('HYP','SUBST'):s['proof'][0]['rule']=mode
 elif mode=='selfMP':j,r=next((j,r)for j,r in enumerate(s['proof'])if r['rule']=='MP');r['args'][0]=j
 elif mode=='forwardGEN':next(r for r in s['proof']if r['rule']=='GEN')['args'][1]=len(s['proof'])
 elif mode=='free17GEN':next(r for r in s['proof']if r['rule']=='GEN')['args'][0]=term('NUM',17)
 elif mode=='wrong_export':next(r for r in s['proof']if r['rule']=='CALL')['args'][0]='assumed_alpha'
 else:c['templates'][0]['output']=term('NUM',1)
 reject(c,mode)
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'INDEPENDENT_COMMON_SHALLOW_P0_AND_GAMMA10_PREFRESHENING_PASS','checker_sha256':hashlib.sha256(CHECKER.read_bytes()).hexdigest(),'source_reader_sha256':REFPIN,'native_reader_sha256':RP,'source_audit_note_sha256':NP,'certificate_sha256':CP,'source_sha256':SP,'old_witness_sha256':OP,'old_P_P0':[7415,7385],'actual_P_P0':[11490,11484],'old_clause_ids':oldids,'actual_clause_ids':newids,'whole_substitution':[17,24],'capture_occurrences':1,'capture_source_root_body':[7355,7354],'capture_binder_fresh':[24,101],'source_common_input_free_labels':[1,24],'naive_input_free_labels':[1],'support_substitution_preserves_common':True,'all_guard_interfaces_match':True,'accepted_clause_intake':intake,'isolated_prefreshening_free_labels':[1,17],'native_templates':98,'new_native_rows':2575,'native_guards':33,'negative_controls':negative,'seconds':time.monotonic()-START,'scope':'Source intake of accepted Gamma0..7 and exact isolated old7355->Q101 S(body7354,24,101). No free17->24 proof transport, full Gamma10, P0/P, resource bound or kernel claim.'}
assert report['seconds']<25
raw=(json.dumps(report,indent=2)+'\n').encode();assert len(raw)<3*1048576
with(OWN/'shallow-p0-prefreshening-independent-check.json').open('xb')as f:f.write(raw)
print(json.dumps(report,indent=2))
