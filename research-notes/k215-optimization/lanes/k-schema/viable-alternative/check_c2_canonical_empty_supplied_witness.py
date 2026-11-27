"""Check exact canonical-premise consumption and native row failures."""
from pathlib import Path
from functools import lru_cache
from datetime import datetime,timezone
import copy,json,hashlib,time
H=Path(__file__).resolve().parent;START=time.monotonic()
CP='a7b288eb50822379cafbed454020a16934b56a85773138e0fc86e80b31bec32c';WP='ca1fa0f1cd297eeab4814eeeb9a2a0543fc9a48359e423737a4147c50411cbad';BP='18dfa1772d64443596b5ef79668bfb057b3b9c185940ea03d6d1f9371d1271c5';SP='07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f'
def load(name,pin):
 raw=(H/name).read_bytes();assert hashlib.sha256(raw).hexdigest()==pin;return json.loads(raw)
C=load('native-c2-canonical-empty-supplied-witness-certificate.json',CP);W=load('native-c2-whole-witness-coordinate-certificate.json',WP);B=load('native-c2-canonical-empty-antecedent-certificate.json',BP);S=load('x0-full-definition-block-v1.json',SP)
reader=H/'review_native_empty_relation_steps.py';assert hashlib.sha256(reader.read_bytes()).hexdigest()=='c4058807e8ae9eb19d45662e52bc4e8b84bca72ec5fa000e96040c2893cca9d1'
env={'__file__':str(reader)};exec(compile(reader.read_text().split('SUBPIN=')[0],str(reader),'exec'),env);replay=env['ns']['replay']
def check(c):
 assert time.monotonic()-START<25
 assert c['source_witness_sha256']==WP and c['antecedent_bridge_sha256']==BP
 assert c['terms'][:len(W['terms'])]==W['terms'] and c['templates'][:140]==W['templates'] and len(c['templates'])==144
 ts=c['terms'];pool={tuple(t):i for i,t in enumerate(ts)};assert len(pool)==len(ts);I=lambda a,b:pool['I',a,b]
 def importer(other):
  @lru_cache(None)
  def im(j):
   t=other['terms'][j];return pool[tuple(t)] if t[0] in ('NUM','VAR') else pool[t[0],im(t[1]),im(t[2])]
  return im
 tr=importer(B);sin=importer(S);by={s['name']:s for s in c['templates']}
 for old in B['templates']:
  new=by[old['name']]
  for key in ('parameters',):assert new[key]==[tr(i) for i in old[key]]
  for key in ('guards','disequalities'):assert new[key]==[[tr(i) for i in p]for p in old[key]]
  assert new['output']==tr(old['output']) and new['endpoint']==old['endpoint'] and len(new['proof'])==len(old['proof'])
  for a,b in zip(old['proof'],new['proof']):
   k=a['rule'];args=a['args'];assert b['rule']==k and b['formula']==tr(a['formula'])
   if k in ('MP','CODE_ALIAS_R00'):want=args
   elif k=='GEN':want=[tr(args[0]),args[1]]
   elif k=='CALL':want=[args[0],[tr(i) for i in args[1]],args[2]]
   elif k=='R8':want=[*[tr(i) for i in args[:4]],args[4]]
   else:want=[tr(i) for i in args]
   assert b['args']==want
 bridge=by[B['roots'][0]];w=by[W['roots'][0]];root=c['templates'][-1]
 canonical=sin(S['roots']['EmptyClass_X17']);oldEC,existential=ts[w['output']][1:]
 assert bridge['output']==I(canonical,oldEC)
 assert c['definitions']=={**W['definitions'],'CanonicalEmptyClass17':canonical,'SuppliedWitnessAntecedent17':oldEC,'ActualConstantWitness22_23':existential}
 assert root['name']=='canonicalEmptyClass17SuppliesActualConstantWitness22_23' and c['roots']==[root['name']] and root['output']==I(canonical,existential)
 assert not(root['parameters'] or root['guards']) and root['endpoint']==4 and len(root['proof'])==5
 want=[('CALL',[bridge['name'],[],[]],bridge['output']),('CALL',[w['name'],[],[]],w['output']),('CALL',['composition',[canonical,oldEC,existential],[]],I(bridge['output'],I(w['output'],root['output']))),('MP',[2,0],I(w['output'],root['output'])),('MP',[3,1],root['output'])]
 assert root['proof']==[{'rule':k,'args':a,'formula':f} for k,a,f in want]
 expected=sorted({tuple(sorted(p)) for s in (bridge,w) for p in s['disequalities']})
 assert root['disequalities']==[list(p)for p in expected] and len(expected)==270
 for a,b in expected:assert ts[a][0]==ts[b][0]=='NUM' and ts[a][1]!=ts[b][1]
 @lru_cache(None)
 def fv(j):
  t=ts[j]
  if t[0]=='NUM':assert t[1]==1;return frozenset()
  if t[0]=='I':return fv(t[1])|fv(t[2])
  if t[0]=='R':return frozenset(ts[k][1]for k in t[1:])
  assert t[0]=='Q';return fv(t[2])-{ts[t[1]][1]}
 assert fv(canonical)=={1,17} and fv(existential)=={1,17,19,20}
 done,sizes,depths,counts=replay(c)
 return {'templates':len(done),'terms':len(ts),'unchanged_actual_witness_templates':140,'bridge_rows':len(bridge['proof']),'bridge_guards':len(bridge['disequalities']),'consumption_rows':5,'guards':len(expected),'canonical_source_root':S['roots']['EmptyClass_X17'],'same_existential_output':existential,'free_labels':sorted(fv(root['output'])),'tree_nodes':sizes[root['name']],'tree_depth':depths[root['name']]}
result=check(C);negative=[]
for mode in ('drop_canonical_premise','wrong_bridge_orientation','wrong_witness_call','wrong_composition_actual','wrong_first_MP','wrong_second_MP','open_assumption','change_output_witness'):
 c=copy.deepcopy(C);r=c['templates'][-1];d=c['definitions']
 if mode=='drop_canonical_premise':r['output']=d['ActualConstantWitness22_23']
 elif mode=='wrong_bridge_orientation':r['proof'][0]['formula']=d['CanonicalEmptyClass17']
 elif mode=='wrong_witness_call':r['proof'][1]['args'][0]=B['roots'][0]
 elif mode=='wrong_composition_actual':r['proof'][2]['args'][1][1]=d['CanonicalEmptyClass17']
 elif mode=='wrong_first_MP':r['proof'][3]['args']=[2,1]
 elif mode=='wrong_second_MP':r['proof'][4]['args']=[3,0]
 elif mode=='open_assumption':r['proof'][0]['rule']='HYP'
 else:r['output']=d['Constant_row_body']
 try:check(c)
 except (AssertionError,KeyError,IndexError,ValueError):negative.append(mode)
 else:raise AssertionError(mode)
for label in ('wrong_bridge_GEN','wrong_bridge_Alpha','bad_bridge_MP'):
 c=copy.deepcopy(C);sc=c['templates'][-2];pool={tuple(t):i for i,t in enumerate(c['terms'])}
 if label=='wrong_bridge_GEN':next(r for r in sc['proof']if r['rule']=='GEN')['args'][0]=pool['NUM',17]
 elif label=='wrong_bridge_Alpha':
  rr=next(r for r in sc['proof']if r['rule']=='CALL'and 'Alpha' in r['args'][0]);rr['args'][1][0]=pool['NUM',17]
 else:
  j,rr=next((j,r)for j,r in enumerate(sc['proof'])if r['rule']=='MP');rr['args'][0]=j
 try:replay(c)
 except (AssertionError,KeyError,IndexError,ValueError):negative.append(label)
 else:raise AssertionError(label)
for idx in (0,39,78,117,156,195,234,269):
 c=copy.deepcopy(C);del c['templates'][-1]['disequalities'][idx]
 try:replay(c)
 except (AssertionError,KeyError,IndexError,ValueError):negative.append('missing_guard_'+str(idx))
 else:raise AssertionError(idx)
assert time.monotonic()-START<25
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'CANONICAL_PREMISE_ACTUAL_WITNESS_LOCAL_CHECKS_PASS','certificate_sha256':CP,'bridge_sha256':BP,'witness_sha256':WP,'source_sha256':SP,'checker_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'result':result,'negative_controls':negative,'seconds':time.monotonic()-START,'scope':'Actual same Ex22/Ex23 witness supplied from canonical EC17; P/U and output graph normalization are still separate.'}
out=H/'native-c2-canonical-empty-supplied-witness-check.json';assert not out.exists();out.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps({'status':report['status'],'result':result,'negative_controls':len(negative),'seconds':report['seconds']},indent=2))
