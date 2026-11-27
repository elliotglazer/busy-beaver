"""Independent exact reverse U-PS Gamma5 audit, adapted from pinned Gamma4 reader.
No producer code, proof-generation code or unproved substitution rule executes.
"""
from pathlib import Path
from functools import lru_cache
from datetime import datetime,timezone
from collections import Counter
import ast,copy,json,hashlib,time
OWN=Path(__file__).resolve().parent
CHECKER=Path(__file__).resolve()
REF=OWN.parent/'logical-basis/bb195-metatheory/check-u-ps-gamma4-reverse-independent.py'
assert hashlib.sha256(REF.read_bytes()).hexdigest()=='1678154e71487a318452155e7aa117d89ad5be90d85845a55143323a575bc095'
prefix=REF.read_text().split('# Independently decode the full typed equality-filter')[0]
prefix=prefix.replace('native-u-ps-gamma4-reverse-certificate.json','native-u-ps-gamma5-reverse-certificate.json').replace('1c501f2a0e1f043a650fd3739a4fec45cd47f77e0a7c1bf0d9655951b10b2ea7','3cc05036561f2e4f52c59367146dc06419ddb7d29296c89e75f7bdc09b315e85')
prefix=prefix.replace('assert og[4]==om[6798] and tg[4]==sm[12722] and ng[4]==sm[11794]','assert og[5]==om[6875] and ng[5]==sm[11828]')
prefix=prefix.replace('range(4)','range(5)').replace('og[4]','og[5]').replace('ng[4]','ng[5]').replace('Gamma4','Gamma5').replace('==11794','==11828').replace('==6798','==6875')
env={'__file__':str(REF)};exec(compile(prefix,str(REF),'exec'),env)
globals().update({k:v for k,v in env.items()if k not in('__file__','__builtins__')})
assert C['source_pin']==P['source_pin']=='70cfd2c7fb18e49ac47d0e2ce9b578f4d3ef69943a8bad1efd72d167cea5ddfd'
proofnote=QDIR/'native-u-ps-gamma5-reverse-proof.txt'
assert hashlib.sha256(proofnote.read_bytes()).hexdigest()=='87bcc290f7667edf604b160d3bd75bc1d51848ea529e3d853bdec72bd1d5a1b0'
R=lambda x,y:mk('R',num(x),num(y))
iff=lambda a,b:And(i(a,b),i(b,a))
Nb=lambda z,x,y:And(q(z,iff(R(x,z),R(y,z))),q(z,iff(R(z,x),R(z,y))))
Dom=lambda z,x:q(z,i(R(1,z),R(x,z)))

def pairfilter(j,labels):
 u,v,tr,ts,x,y=labels
 du,j=allguard(j,u);dv,j=allguard(j,v)
 # The next nodes are direct existential witnesses. There is no extra Well
 # premise treating the two outer objects as a relation/support pair.
 dr,j=conj(exists(j,tr));ds,j=conj(exists(j,ts));well,fil=conj(j)
 dx,j=allguard(fil,x);dy,matrix=allguard(j,y)
 lr,rl=conj(matrix);at,meet=imp(lr);assert imp(rl)==(meet,at)
 ar,notpair=conj(meet);pair,bot=imp(notpair);assert bot==F
 n1,n2=conj(pair)
 return {'Well':well,'Filter':fil,'Matrix':matrix,'AppT':at,'AppR':ar,'Nb1':n1,'Nb2':n2,'Objects':[du,dv],'WitnessDomains':[dr,ds],'MemberDomains':[dx,dy]}
a=pairfilter(og[5],(28,29,22,23,6,7))
b=pairfilter(actual,(28,29,30,31,32,33))
la=pairfilter(aligned,(28,29,22,23,6,7))
assert a['Objects']==[Dom(2,28),Dom(2,29)]
assert b['Objects']==[Dom(29,28),Dom(30,29)]
assert la['Objects']==a['Objects']
fields=[('Well',6563,10861),('Matrix',6852,11805),('AppT',6569,10904),('AppR',6579,10922),('Nb1',6823,1029),('Nb2',6840,1637)]
for key,oid,nid in fields:assert a[key]==om[oid]and b[key]==sm[nid]
assert a['Nb1']==Nb(100,6,28)and a['Nb2']==Nb(100,7,29)
assert b['Nb1']==Nb(4096,32,28)and b['Nb2']==Nb(4096,33,29)
assert fv(a['AppR'])=={1,17,6,7}and fv(la['AppR'])=={1,26,6,7}and fv(b['AppR'])=={1,26,32,33}
assert fv(actual)==fv(aligned)=={1,26}and db(actual)==db(aligned)
assert captures==[(17,26,26,101)]
NAME='actualUPSourceGamma5ToAlignedOldGamma5';sc=C['templates'][-1]
assert C['roots']==[NAME]and sc['name']==NAME and not sc['parameters']and not sc['guards']
assert cm[sc['output']]==i(actual,aligned)and len(sc['proof'])==23960 and len(sc['disequalities'])==202
for x,y in sc['disequalities']:assert C['terms'][x][0]==C['terms'][y][0]=='NUM'and C['terms'][x][1]!=C['terms'][y][1]
assert all(r['rule']in('CALL','MP','GEN')for r in sc['proof'])
assert not any(r['rule']=='CODE_ALIAS_R00'for s in C['templates']for r in s['proof'])
rp=H/'check-native-library-q218.py';RP='b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750'
assert hashlib.sha256(rp.read_bytes()).hexdigest()==RP
base_reader=W/'lanes/equality-seed/full-q-n-calculus/review_native_implication_transport.py'
assert hashlib.sha256(base_reader.read_bytes()).hexdigest()=='e5c1ef4a68cd35245203af5062dd8320c0f258728b2aeda5e680889bd71e934e'
body=[]
for st in ast.parse(rp.read_text()).body:
 if isinstance(st,ast.Assign)and isinstance(st.targets[0],ast.Tuple):break
 body.append(st)
e={'__file__':str(rp)};exec(compile(ast.Module(body=body,type_ignores=[]),str(rp),'exec'),e)
replay=e['ns']['replay'];done,_,_,counts=replay(C);assert len(done)==98
negative=[]
def reject(c,label):
 assert time.monotonic()-START<25
 try:replay(c)
 except(AssertionError,KeyError,IndexError,TypeError,ValueError):negative.append(label)
 else:raise AssertionError(('corruption accepted',label))
for idx in(0,34,67,101,134,167,201):
 c=copy.deepcopy(C);del c['templates'][-1]['disequalities'][idx];reject(c,'missing_guard_'+str(idx))
for mode in('forward','falsity','drop_actual_premise','wrong_Gamma4_input','output_PT_input','HYP','unpaid_SUBST','self_MP','GEN_forward','GEN_free_relation','GEN_object28','reverse_probe','wrong_alpha_target','parent_corruption'):
 c=copy.deepcopy(C);s=c['templates'][-1];ts=c['terms'];ix={tuple(t):j for j,t in enumerate(ts)}
 def term(*z):
  if z not in ix:ix[z]=len(ts);ts.append(list(z))
  return ix[z]
 @lru_cache(None)
 def put(j):
  t=ct[j];return term(*t)if t[0]in('NUM','VAR')else term(t[0],put(t[1]),put(t[2]))
 if mode=='forward':s['output']=put(i(aligned,actual));s['proof'][s['endpoint']]['formula']=s['output']
 elif mode=='falsity':s['output']=put(F)
 elif mode=='drop_actual_premise':s['output']=put(aligned)
 elif mode=='wrong_Gamma4_input':s['output']=put(i(ng[4],aligned));s['proof'][s['endpoint']]['formula']=s['output']
 elif mode=='output_PT_input':s['output']=put(i(tg[5],aligned));s['proof'][s['endpoint']]['formula']=s['output']
 elif mode=='HYP':s['proof'][0]['rule']='HYP'
 elif mode=='unpaid_SUBST':s['proof'][0]['rule']='SUBST'
 elif mode=='self_MP':j,r=next((j,r)for j,r in enumerate(s['proof'])if r['rule']=='MP');r['args'][0]=j
 elif mode=='GEN_forward':next(r for r in s['proof']if r['rule']=='GEN')['args'][1]=len(s['proof'])
 elif mode=='GEN_free_relation':next(r for r in s['proof']if r['rule']=='GEN')['args'][0]=term('NUM',26)
 elif mode=='GEN_object28':next(r for r in s['proof']if r['rule']=='GEN'and ts[r['args'][0]]==['NUM',28])['args'][0]=term('NUM',26)
 elif mode=='reverse_probe':next(r for r in s['proof']if r['rule']=='CALL'and r['args'][0]=='neighborhoodProbe4096To100')['args'][0]='neighborhoodProbe100To4096'
 elif mode=='wrong_alpha_target':next(r for r in s['proof']if r['rule']=='CALL'and r['args'][0]=='nativeAlphaLiftQuantifiedInputs')['args'][1][0]=term('NUM',26)
 else:c['templates'][0]['output']=term('NUM',1)
 reject(c,mode)
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'INDEPENDENT_U_PS_GAMMA5_REVERSE_PASS','certificate_sha256':PIN,'checker_sha256':hashlib.sha256(CHECKER.read_bytes()).hexdigest(),'adapted_gamma4_checker_sha256':hashlib.sha256(REF.read_bytes()).hexdigest(),'reader_sha256':RP,'base_reader_sha256':hashlib.sha256(base_reader.read_bytes()).hexdigest(),'source_sha256':SP,'old_witness_sha256':OP,'handoff_sha256':hashlib.sha256(proofnote.read_bytes()).hexdigest(),'literal_parent_templates':97,'templates':len(done),'root_rows':23960,'root_guards':202,'actual_path':[13199,12236,12230,11828],'old_path':[18676,7436,7385,6875],'zero_indexed_Gamma':5,'excluded_output_PT':13164,'full_P0_substitution':[17,26],'full_P0_capture_freshenings':captures,'selected_child_equals_local_substitution':True,'free_labels':[1,26],'outer_objects':[28,29],'old_relation_support_members':[22,23,6,7],'actual_relation_support_members':[30,31,32,33],'source_fields':fields,'matrix':'App(T,x,y) iff (App(R,x,y) AND NOT(Nb(x,u) AND Nb(y,v)))','negative_controls':negative,'native_rule_counts':dict(counts),'seconds':time.monotonic()-START,'scope':'Exact reverse U-input PS Gamma5 child only, after capture-safe free17-to26 interface alignment. No outer P alpha, other reverse P0 clauses, whole P/U, X0, resource bound or kernel claim.'}
assert report['seconds']<25
out=OWN/'q-u-ps-gamma5-reverse-independent-check.json';raw=(json.dumps(report,indent=2)+'\n').encode();assert len(raw)<3*1048576
with out.open('xb')as f:f.write(raw)
print(json.dumps(report,indent=2))
