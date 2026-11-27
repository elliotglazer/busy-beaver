"""Independent exact canonical-premise bridge and actual witness consumption."""
from pathlib import Path
from functools import lru_cache
from collections import Counter
from datetime import datetime,timezone
import ast,copy,hashlib,json,time
START=time.monotonic();H=Path(__file__).resolve().parent;W=H.parents[2];K=W/'lanes/k-schema/viable-alternative'
CP='a7b288eb50822379cafbed454020a16934b56a85773138e0fc86e80b31bec32c';WP='ca1fa0f1cd297eeab4814eeeb9a2a0543fc9a48359e423737a4147c50411cbad';BP='18dfa1772d64443596b5ef79668bfb057b3b9c185940ea03d6d1f9371d1271c5';SP='07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f'
def load(p,pin):
 raw=p.read_bytes();assert len(raw)<=3*1024*1024 and hashlib.sha256(raw).hexdigest()==pin;return json.loads(raw)
C=load(K/'native-c2-canonical-empty-supplied-witness-certificate.json',CP);V=load(K/'native-c2-whole-witness-coordinate-certificate.json',WP);B=load(K/'native-c2-canonical-empty-antecedent-certificate.json',BP);S=load(K/'x0-full-definition-block-v1.json',SP)
assert len(C['templates'])==144 and C['templates'][:140]==V['templates'] and C['terms'][:len(V['terms'])]==V['terms'] and C['source_witness_sha256']==WP and C['antecedent_bridge_sha256']==BP
ct=[];pool={};bt=[];bp={}
u=H/'check-native-actual-c2-constant-edge-independent.py';assert hashlib.sha256(u.read_bytes()).hexdigest()=='b0628b645f966ba14a218e24766edd2e490e5dcb879f9b115598949196f07711'
names={'mk','canon','imp','conj','allguard','exists','bind','db','fv','bound'}
exec(compile(ast.Module(body=[n for n in ast.parse(u.read_text()).body if isinstance(n,ast.FunctionDef) and n.name in names],type_ignores=[]),str(u),'exec'))
num=lambda n:mk('NUM',n);F=num(1);i=lambda a,b:mk('I',a,b);q=lambda x,a:mk('Q',num(x),a);neg=lambda a:i(a,F);And=lambda a,b:neg(i(a,neg(b)))
cm=canon(C['terms']);vm=canon(V['terms']);bm=canon(B['terms']);sm=canon(S['terms']);ci={x:j for j,x in enumerate(cm)};assert len(ci)==len(cm)
# Full structural import audit, including all generic interfaces and proof rows.
mp=[ci[x] for x in bm];by={s['name']:s for s in C['templates']};oldnames={s['name'] for s in V['templates']};added=[];import_rows=0
for s in B['templates']:
 expected=copy.deepcopy(s)
 expected['parameters']=[mp[j] for j in s['parameters']]
 for field in ('guards','disequalities'):expected[field]=[[mp[j] for j in a] for a in s[field]]
 expected['output']=mp[s['output']]
 for r,z in zip(expected['proof'],s['proof']):
  k=z['rule'];a=z['args'];r['formula']=mp[z['formula']]
  if k in ('MP','CODE_ALIAS_R00'):r['args']=copy.deepcopy(a)
  elif k=='GEN':r['args']=[mp[a[0]],a[1]]
  elif k=='CALL':assert len(a)==3;r['args']=[a[0],[mp[j] for j in a[1]],copy.deepcopy(a[2])]
  elif k=='R8':assert len(a)==5;r['args']=[*[mp[j] for j in a[:4]],copy.deepcopy(a[4])]
  else:assert k in ('H1','H2','H3','H4','H5','H6','SYM','GATE_Q218');r['args']=[mp[j] for j in a]
 assert expected==by[s['name']]
 if s['name'] not in oldnames:added.append(s['name']);import_rows+=len(s['proof'])
assert added==[s['name'] for s in C['templates'][140:143]] and len(added)==3
bridge=by[B['roots'][0]];prior=by[V['roots'][0]];root=C['templates'][-1]
a=sm[S['roots']['EmptyClass_X17']];b,consequent=imp(vm[prior['output']])
assert b==vm[30834] and consequent==vm[32259]
assert cm[bridge['output']]==i(a,b) and fv(a)==fv(b)=={1,17} and db(a)==db(b)
assert cm[root['output']]==i(a,consequent) and C['roots']==[root['name']] and not root['parameters'] and not root['guards']
assert root['name']=='canonicalEmptyClass17SuppliesActualConstantWitness22_23'
assert {k:cm[v] for k,v in C['definitions'].items() if k in V['definitions']}=={k:vm[v] for k,v in V['definitions'].items()}
assert [cm[C['definitions'][k]] for k in ('CanonicalEmptyClass17','SuppliedWitnessAntecedent17','ActualConstantWitness22_23')]==[a,b,consequent]
# Exact composition chain, with both supplied closed theorems actually consumed.
A,BB,CC=map(ci.__getitem__,(a,b,consequent));out=root['output'];bo=bridge['output'];po=prior['output'];ix={tuple(t):j for j,t in enumerate(C['terms'])};ii=lambda x,y:ix['I',x,y]
major=ii(bo,ii(po,out))
expected_rows=[{'rule':'CALL','args':[bridge['name'],[],[]],'formula':bo},{'rule':'CALL','args':[prior['name'],[],[]],'formula':po},{'rule':'CALL','args':['composition',[A,BB,CC],[]],'formula':major},{'rule':'MP','args':[2,0],'formula':ii(po,out)},{'rule':'MP','args':[3,1],'formula':out}]
assert root['proof']==expected_rows and root['endpoint']==4
need={frozenset(x) for s in (bridge,prior) for x in s['disequalities']};assert {frozenset(x) for x in root['disequalities']}==need and len(root['disequalities'])==len(need)==270
for s in (bridge,root):
 for x,y in s['disequalities']:assert C['terms'][x][0]==C['terms'][y][0]=='NUM' and C['terms'][x][1]!=C['terms'][y][1]
assert len(bridge['disequalities'])==78
# Same output literally preserves the reviewed actual Ex22/Ex23 properties.
row=exists(consequent,22);dr,exsup=conj(row);sup=exists(exsup,23);bundle,extra=conj(sup)
assert row==vm[V['definitions']['Constant_row_body']] and bundle==vm[V['definitions']['PUEmptyClass_support_body']]
assert fv(i(a,consequent))=={1,17,19,20}
rp=H/'check-native-irreflexivity-r00.py';RDP='bc5e209ec3c4d016b91ce0e02ad5a6f19e0318f4b5e7f564422f33398ddf4c89';assert hashlib.sha256(rp.read_bytes()).hexdigest()==RDP
body=[]
for n in ast.parse(rp.read_text()).body:
 if isinstance(n,ast.Assign) and isinstance(n.targets[0],ast.Tuple):break
 body.append(n)
env={'__file__':str(rp)};exec(compile(ast.Module(body=body,type_ignores=[]),str(rp),'exec'),env);replay=env['ns']['replay_alias']
done,sizes,depths,counts=replay(C);assert len(done)==144
negative=[]
def reject(b,label):
 assert time.monotonic()-START<25
 try:replay(b)
 except (AssertionError,KeyError,IndexError,TypeError,ValueError):negative.append(label)
 else:raise AssertionError(('corruption accepted',label))
for k in (0,1,39,78,117,156,195,234,269):
 z=copy.deepcopy(C);del z['templates'][-1]['disequalities'][k];reject(z,'removed_root_guard_'+str(k))
for mode in ('drop_canonical_premise','wrong_bridge_CALL','wrong_witness_CALL','wrong_composition_middle','wrong_first_MP','wrong_second_MP','bridge_wrong_GEN','bridge_bad_alpha_actual','bridge_open_HYP','bridge_self_MP','changed_existential_output'):
 z=copy.deepcopy(C);r=z['templates'][-1];br=z['templates'][-2];ts=z['terms'];pool2={tuple(t):j for j,t in enumerate(ts)}
 def term(*t):
  if t not in pool2:pool2[t]=len(ts);ts.append(list(t))
  return pool2[t]
 if mode=='drop_canonical_premise':r['output']=CC
 elif mode=='wrong_bridge_CALL':r['proof'][0]['args'][0]=prior['name']
 elif mode=='wrong_witness_CALL':r['proof'][1]['args'][0]=bridge['name']
 elif mode=='wrong_composition_middle':r['proof'][2]['args'][1][1]=A
 elif mode=='wrong_first_MP':r['proof'][3]['args']=[2,1]
 elif mode=='wrong_second_MP':r['proof'][4]['args']=[3,0]
 elif mode=='bridge_wrong_GEN':next(x for x in br['proof'] if x['rule']=='GEN')['args'][0]=pool2['NUM',1]
 elif mode=='bridge_bad_alpha_actual':next(x for x in br['proof'] if x['rule']=='CALL' and x['args'][0]=='nativeAlphaLiftQuantifiedInputs')['args'][1][0]=pool2['NUM',1]
 elif mode=='bridge_open_HYP':br['proof'][0]['rule']='HYP'
 elif mode=='bridge_self_MP':
  j,x=next((j,x) for j,x in enumerate(br['proof']) if x['rule']=='MP');x['args'][0]=j
 else:
  # Replace the promised actual existential by its unbound row matrix.
  r['output']=term('I',A,ci[row]);r['proof'][4]['formula']=r['output']
 reject(z,mode)
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'INDEPENDENT_CANONICAL_EMPTY_ACTUAL_C2_WITNESS_PASS','certificate_sha256':CP,'source_witness_sha256':WP,'bridge_sha256':BP,'definition_source_sha256':SP,'checker_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'reader_sha256':RDP,'templates_replayed':len(done),'literal_source_templates':140,'imported_templates':added,'imported_rows_checked':import_rows,'bridge_rows':len(bridge['proof']),'bridge_guards':78,'composition_rows':5,'root_guards':270,'canonical_source_root':284,'old_antecedent_root':30834,'unchanged_actual_witness_root':32259,'same_Ex22_Ex23_bundle':True,'free_labels':[1,17,19,20],'tree_nodes':sizes[root['name']],'tree_depth':depths[root['name']],'negative_controls':negative,'seconds':time.monotonic()-START,'scope':'Canonical EmptyClass actually supplies unchanged old-convention constant witness. No hygienic P/U normalization, full C2/X0, cardinal D/J/Zero or kernel theorem.'}
assert report['seconds']<25
out=H/'c2-canonical-supplied-witness-independent-check.json';assert not out.exists();out.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report))
