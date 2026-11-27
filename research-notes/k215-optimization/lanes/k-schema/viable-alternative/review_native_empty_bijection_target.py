"""Independent bounded exact-source and native replay for empty bijection target."""
from pathlib import Path
from functools import lru_cache
from collections import Counter
from datetime import datetime,timezone
import copy,hashlib,json,time
START=time.monotonic();H=Path(__file__).resolve().parent;W=H.parents[2];M=W/'lanes/logical-basis/bb195-metatheory'
def load(p,pin):
 raw=p.read_bytes();assert hashlib.sha256(raw).hexdigest()==pin;return json.loads(raw)
CP='fb8cd46e4fc7a39d3778e5b8d3c506ff92a951b228f65610f176e51406576798';PP='ae6510449e239887c2f73a86e60234afdbc3ae6c6fbcab88173b5ad21ab559d7'
C=load(M/'native-empty-bijection-target-certificate.json',CP)
prior=H/'review_native_empty_source_function.py'
# Retain independent full Pair/App/Fun/Bij source reconstruction and parent audit.
env={'__file__':str(prior)};exec(compile(prior.read_text().split('\nresult=check(C);negative=[]')[0],str(prior),'exec'),env)
P=env['C'];assert env['CP']==PP;env['check'](P);replay=env['replay']
NAMES=['emptyGraphHasNoPreimageFixed','emptySurjectionHasEmptyTargetFixed','emptyBijectionHasEmptyTargetFixed']
def check(c):
 assert time.monotonic()-START<25
 assert c['parent_certificate_sha256']==PP and c['templates'][:112]==P['templates']
 assert c['terms'][:len(P['terms'])]==P['terms'] and len(c['templates'])==115 and c['labels']==P['labels']
 ts=c['terms'];pool={tuple(t):j for j,t in enumerate(ts)}
 n=lambda x:pool['NUM',x];I=lambda a,b:pool['I',a,b];Q=lambda x,a:pool['Q',n(x),a];R=lambda x,y:pool['R',n(x),n(y)]
 neg=lambda a:I(a,n(1));AND=lambda a,b:neg(I(a,neg(b)));EX=lambda x,a:neg(Q(x,neg(a)))
 D=lambda x:Q(2,I(R(1,2),R(x,2)));AllD=lambda x,a:Q(x,I(D(x),a))
 d=P['definitions'];A=d['App_ruv'];NF=AllD(6,AllD(7,neg(A)));NX=AllD(6,neg(d['Class_Xu']));NY=AllD(7,neg(d['Class_Yv']))
 PRE=EX(6,AND(D(6),A));NOPRE=AllD(7,neg(PRE));ONTO=AllD(7,I(d['Class_Yv'],PRE));BIJ=AND(d['Fun_fXY'],AND(d['Injective_f'],ONTO));HYP=AND(NX,BIJ)
 assert NF==d['NoApp'] and NX==d['EmptyClass_X'] and NY==d['EmptyClass_Y'] and ONTO==d['Onto_fY'] and BIJ==d['Bij_fXY']
 assert c['definitions']=={**d,'TargetPreimage':PRE,'NoPreimageAtEachTarget':NOPRE,'EmptySourceBijectionPremise':HYP}
 assert c['roots']==NAMES
 small={(1,6),(1,7),(2,6),(2,7),(6,7)};large=small|{(5,7),(7,8),(7,9),(7,10),(7,100),(7,11)}
 endpoints=[I(NF,NOPRE),I(NF,I(ONTO,NY)),I(HYP,NY)]
 @lru_cache(None)
 def fv(j):
  t=ts[j]
  if t[0]=='NUM':assert t[1]==1;return frozenset()
  if t[0]=='R':return frozenset(ts[x][1] for x in t[1:])
  if t[0]=='I':return fv(t[1])|fv(t[2])
  assert t[0]=='Q';return fv(t[2])-{ts[t[1]][1]}
 for index,(s,name,out) in enumerate(zip(c['templates'][-3:],NAMES,endpoints)):
  assert s['name']==name and s['output']==out and not(s['parameters'] or s['guards'])
  actual=set()
  for x,y in s['disequalities']:
   assert ts[x][0]==ts[y][0]=='NUM' and type(ts[x][1])is int and type(ts[y][1])is int and ts[x][1]!=ts[y][1]
   actual.add(tuple(sorted((ts[x][1],ts[y][1]))))
  assert actual==(small if index<2 else large) and len(actual)==len(s['disequalities'])
  assert all(row['rule'] not in ('HYP','GATE','CODE_ALIAS_R00') for row in s['proof'])
 assert fv(endpoints[0])=={1,3} and fv(endpoints[1])=={1,3,12} and fv(endpoints[2])=={1,3,11,12}
 done,sizes,depths,counts=replay(c)
 reached=set();rules=set();calls=set()
 def visit(name,j):
  if (name,j) in reached:return
  reached.add((name,j));r=done[name]['proof'][j];k=r['rule']
  if k=='CALL':
   dest=r['args'][0];calls.add(dest);visit(dest,done[dest]['endpoint'])
  else:
   rules.add(k)
   if k=='MP':
    for a in r['args']:visit(name,a)
   elif k=='GEN':visit(name,r['args'][1])
 visit(NAMES[-1],done[NAMES[-1]]['endpoint'])
 assert {'emptyClassForcesFunctionGraphEmptyFixed','emptySurjectionHasEmptyTargetFixed','emptyGraphHasNoPreimageFixed'}<=calls
 assert not {'asDomainEmptyAxiom','asDomainNonempty','emptySupportedPRelationExistsFixed'}&calls
 assert rules<={'R8','H1','H2','H3','H4','H5','H6','SYM','GATE_Q218','MP','GEN','CODE_ALIAS_R00'}
 return {'templates':len(done),'terms':len(ts),'roots':{name:{'rows':len(done[name]['proof']),'tree_nodes':sizes[name],'tree_depth':depths[name],'rules':dict(Counter(r['rule'] for r in done[name]['proof'])),'guards':sorted(small if k<2 else large)} for k,name in enumerate(NAMES)},'reachable_rules':sorted(rules),'required_supplier_calls_present':True,'seconds':time.monotonic()-START}
result=check(C);negative=[]
for mode in ('drop_empty_source','drop_bijection','wrong_target','wrong_preimage_binder','wrong_preimage_domain','replace_onto_by_range','swap_H2_indices','wrong_GEN','wrong_supplier','open_HYP','self_MP'):
 b=copy.deepcopy(C);ts=b['terms'];pool={tuple(t):i for i,t in enumerate(ts)};a,z=b['templates'][-3],b['templates'][-1];d=b['definitions']
 def add(*t):
  if t not in pool:pool[t]=len(ts);ts.append(list(t))
  return pool[t]
 if mode=='drop_empty_source':z['output']=add('I',d['Bij_fXY'],d['EmptyClass_Y'])
 elif mode=='drop_bijection':z['output']=add('I',d['EmptyClass_X'],d['EmptyClass_Y'])
 elif mode=='wrong_target':z['output']=add('I',d['EmptySourceBijectionPremise'],d['EmptyClass_X'])
 elif mode=='wrong_preimage_binder':
  old=d['TargetPreimage'];q=ts[old][1];nq=add('Q',pool['NUM',7],ts[q][2]);d['TargetPreimage']=add('I',nq,pool['NUM',1])
 elif mode=='wrong_preimage_domain':d['TargetPreimage']=d['NoApp']
 elif mode=='replace_onto_by_range':d['Onto_fY']=d['Range_fXY']
 elif mode=='swap_H2_indices':
  r=next(r for r in a['proof'] if r['rule']=='H2');r['args'][0],r['args'][1]=r['args'][1],r['args'][0]
 elif mode=='wrong_GEN':
  r=next(r for r in a['proof'] if r['rule']=='GEN' and r['args'][0]==pool['NUM',6]);r['args'][0]=pool['NUM',7]
 elif mode=='wrong_supplier':next(r for r in z['proof'] if r['rule']=='CALL' and r['args'][0]=='emptyClassForcesFunctionGraphEmptyFixed')['args'][0]='emptyClassForcesRangeGraphEmptyFixed'
 elif mode=='open_HYP':z['proof'][0]['rule']='HYP'
 else:
  j,r=next((j,r) for j,r in enumerate(z['proof']) if r['rule']=='MP');r['args'][0]=j
 try:check(b)
 except (AssertionError,KeyError,IndexError,ValueError):negative.append(mode)
 else:raise AssertionError(mode)
for j in range(11):
 b=copy.deepcopy(C);del b['templates'][-1]['disequalities'][j]
 try:replay(b)
 except (AssertionError,KeyError,IndexError,ValueError):negative.append('missing_final_guard_'+str(j))
 else:raise AssertionError(j)
assert time.monotonic()-START<25
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'INDEPENDENT_EMPTY_BIJECTION_TARGET_PASS','certificate_sha256':CP,'parent_sha256':PP,'note_sha256':hashlib.sha256((M/'native-empty-bijection-target-proof.txt').read_bytes()).hexdigest(),'checker_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'result':result,'negative_controls':negative,'elapsed_seconds':time.monotonic()-START,'scope':'Fixed-label conditional empty-target theorem only; no inverse graph, typed U witness, X0/J or kernel theorem.'}
out=H/'native-empty-bijection-target-independent-check.json';assert not out.exists();out.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report,indent=2))
