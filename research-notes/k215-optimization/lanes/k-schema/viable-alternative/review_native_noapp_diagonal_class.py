"""Independent paid diagonal specialization audit; compact DAG only."""
from pathlib import Path
from functools import lru_cache
from collections import Counter
from datetime import datetime,timezone
import copy,hashlib,json,time
START=time.monotonic();H=Path(__file__).resolve().parent;W=H.parents[2];M=W/'lanes/logical-basis/bb195-metatheory'
CP='64f3aacf759eb4170c866efd85091397fb93c9334a937fa6d7e96135d3da2f55';PP='a3338054872fdf2839bb862761379229437eb6135f505c62f0fa848a35637b18'
def load(p,pin):
 raw=p.read_bytes();assert hashlib.sha256(raw).hexdigest()==pin;return json.loads(raw)
C=load(M/'native-noapp-diagonal-class-certificate.json',CP)
reader=H/'review_native_empty_relation_steps.py';assert hashlib.sha256(reader.read_bytes()).hexdigest()=='c4058807e8ae9eb19d45662e52bc4e8b84bca72ec5fa000e96040c2893cca9d1'
env={'__file__':str(reader)};exec(compile(reader.read_text().split('\nresults={}')[0],str(reader),'exec'),env)
P=env['S'];assert env['SUBPIN']==PP;env['check'](P,'subset');replay=env['ns']['replay']
NAMES=['noApplicationsImpliesEmptyDiagonalClass11Fixed','subrelationOfEmptyGraphHasEmptyClass11Fixed']
GUARDS={(1,7),(2,6),(2,7),(5,6),(5,7),(6,7),(6,8),(6,9),(6,10),(6,100),(7,8),(7,9),(7,10),(7,100),(7,11)}
def check(c):
 assert time.monotonic()-START<25
 assert c['parent_certificate_sha256']==PP and c['templates'][:111]==P['templates'] and c['terms'][:len(P['terms'])]==P['terms'] and c['labels']==P['labels']
 assert len(c['templates'])==113 and c['roots']==NAMES
 ts=c['terms'];pool={tuple(t):i for i,t in enumerate(ts)}
 n=lambda x:pool['NUM',x];I=lambda a,b:pool['I',a,b];Q=lambda x,a:pool['Q',n(x),a];R=lambda x,y:pool['R',n(x),n(y)]
 N=lambda a:I(a,n(1));And=lambda a,b:N(I(a,N(b)));Eq=lambda a,b:And(I(a,b),I(b,a));Ex=lambda x,a:N(Q(x,N(a)))
 D=lambda x:Q(2,I(R(1,2),R(x,2)));AllD=lambda x,a:Q(x,I(D(x),a));ExD=lambda x,a:Ex(x,And(D(x),a))
 Nb=lambda x,y:And(Q(100,Eq(R(x,100),R(y,100))),Q(100,Eq(R(100,x),R(100,y))))
 Sing=lambda x,s:AllD(10,Eq(R(s,10),Nb(10,x)));Dbl=lambda x,y,t:AllD(10,Eq(R(t,10),I(N(Nb(10,x)),Nb(10,y))))
 Pair=lambda x,y:ExD(8,ExD(9,And(Sing(x,8),And(Dbl(x,y,9),Dbl(8,9,5)))))
 App=lambda row,x,y:ExD(5,And(R(row,5),Pair(x,y)))
 DIAG=App(11,6,6);AS=App(11,6,7);EC=AllD(6,N(DIAG));NS=AllD(6,AllD(7,N(AS)))
 NR=AllD(6,AllD(7,N(App(3,6,7))));SUB=AllD(6,AllD(7,I(AS,App(3,6,7))))
 AF=I(D(7),N(AS));BF=I(D(6),N(DIAG));defs=P['definitions']
 assert defs['OtherApp']==AS and defs['OtherNoApp']==NS and defs['NoApp']==NR and defs['OtherSubsetOriginal']==SUB
 assert c['definitions']=={**defs,'OtherDiagonalApp':DIAG,'OtherEmptyClass':EC,'InnerOtherNegativeBody':AF,'SpecializedDiagonalBody':BF}
 @lru_cache(None)
 def replace(j,bound7=False):
  t=ts[j]
  if t[0]=='NUM':assert t[1]==1;return j
  if t[0]=='I':return I(replace(t[1],bound7),replace(t[2],bound7))
  if t[0]=='R':
   a,b=[ts[k][1] for k in t[1:]]
   return R(6 if a==7 and not bound7 else a,6 if b==7 and not bound7 else b)
  assert t[0]=='Q';z=ts[t[1]][1];assert z!=6
  return Q(z,replace(t[2],bound7 or z==7))
 assert replace(AF)==BF
 @lru_cache(None)
 def fv(j):
  t=ts[j]
  if t[0]=='NUM':assert t[1]==1;return frozenset()
  if t[0]=='R':return frozenset(ts[k][1] for k in t[1:])
  if t[0]=='I':return fv(t[1])|fv(t[2])
  assert t[0]=='Q';return fv(t[2])-{ts[t[1]][1]}
 # Target6 is already free in A. This is diagonal instantiation, not freshness.
 assert 6 in fv(AF) and fv(BF)=={1,6,11}
 outputs=[I(NS,EC),I(NR,I(SUB,EC))]
 for k,(s,name,out) in enumerate(zip(c['templates'][-2:],NAMES,outputs)):
  assert s['name']==name and s['output']==out and not(s['parameters'] or s['guards'])
  g=[]
  for a,b in s['disequalities']:
   assert ts[a][0]==ts[b][0]=='NUM' and type(ts[a][1])is int and type(ts[b][1])is int and ts[a][1]!=ts[b][1]
   g.append(tuple(sorted((ts[a][1],ts[b][1]))))
  assert set(g)==GUARDS and len(g)==15
  assert fv(out)==({1,11} if k==0 else {1,3,11})
  assert all(r['rule'] not in ('HYP','GATE','CODE_ALIAS_R00') for r in s['proof'])
 specs=[r for r in c['templates'][-2]['proof'] if r['rule']=='CALL' and r['args'][0]=='nativeSpecializationQuantifiedInputs']
 assert len(specs)==1 and list(specs[0]['args'][1])==[n(7),n(6),AF,BF]
 done,sizes,depths,counts=replay(c)
 reached=set();rules=set();calls=set()
 def visit(name,j):
  if (name,j) in reached:return
  reached.add((name,j));r=done[name]['proof'][j];kind=r['rule']
  if kind=='CALL':
   dest=r['args'][0];calls.add(dest);visit(dest,done[dest]['endpoint'])
  else:
   rules.add(kind)
   if kind=='MP':
    for k in r['args']:visit(name,k)
   elif kind=='GEN':visit(name,r['args'][1])
 visit(NAMES[1],done[NAMES[1]]['endpoint'])
 assert {'emptyRelationHasOnlyEmptySubrelationsFixed','nativeSpecializationQuantifiedInputs',NAMES[0]}<=calls
 assert not {'asDomainEmptyAxiom','asDomainNonempty'}&calls
 return {'templates':len(done),'terms':len(ts),'target_already_free':True,'guards':sorted(GUARDS),'roots':{name:{'rows':len(done[name]['proof']),'rules':dict(Counter(r['rule'] for r in done[name]['proof'])),'tree_nodes':sizes[name],'tree_depth':depths[name]} for name in NAMES},'reachable_rules':sorted(rules),'paid_specialization_and_subset_calls':True}
result=check(C);negative=[]
for mode in ('omit_noapp','omit_subset','reverse_diagonal','wrong_source_row','wrong_diagonal_second_coordinate','wrong_specialization_target','wrong_specialization_source','drop_specialized_domain','wrong_GEN','claim_row_empty','wrong_subset_supplier','open_HYP','self_MP'):
 b=copy.deepcopy(C);ts=b['terms'];pool={tuple(t):j for j,t in enumerate(ts)};a,z=b['templates'][-2:];d=b['definitions']
 def add(*t):
  if t not in pool:pool[t]=len(ts);ts.append(list(t))
  return pool[t]
 if mode=='omit_noapp':a['output']=d['OtherEmptyClass']
 elif mode=='omit_subset':z['output']=add('I',d['NoApp'],d['OtherEmptyClass'])
 elif mode=='reverse_diagonal':a['output']=add('I',d['OtherEmptyClass'],d['OtherNoApp'])
 elif mode=='wrong_source_row':d['OtherNoApp']=d['NoApp']
 elif mode=='wrong_diagonal_second_coordinate':d['OtherDiagonalApp']=d['OtherApp']
 elif mode in ('wrong_specialization_target','wrong_specialization_source','drop_specialized_domain'):
  r=next(r for r in a['proof'] if r['rule']=='CALL' and r['args'][0]=='nativeSpecializationQuantifiedInputs');r['args'][1]=list(r['args'][1])
  if mode=='wrong_specialization_target':r['args'][1][1]=pool['NUM',7]
  elif mode=='wrong_specialization_source':r['args'][1][0]=pool['NUM',6]
  else:r['args'][1][3]=ts[d['SpecializedDiagonalBody']][2]
 elif mode=='wrong_GEN':next(r for r in a['proof'] if r['rule']=='GEN' and r['args'][0]==pool['NUM',6])['args'][0]=pool['NUM',7]
 elif mode=='claim_row_empty':
  rp=add('R',pool['NUM',11],pool['NUM',5]);dom=pool['Q',pool['NUM',2],pool['I',pool['R',pool['NUM',1],pool['NUM',2]],pool['R',pool['NUM',5],pool['NUM',2]]]]
  stronger=add('Q',pool['NUM',5],add('I',dom,add('I',rp,pool['NUM',1])));a['output']=add('I',d['OtherNoApp'],stronger)
 elif mode=='wrong_subset_supplier':next(r for r in z['proof'] if r['rule']=='CALL' and r['args'][0]=='emptyRelationHasOnlyEmptySubrelationsFixed')['args'][0]='emptyRelationSupportedSubsetClosureFixed'
 elif mode=='open_HYP':a['proof'][0]['rule']='HYP'
 else:
  j,r=next((j,r) for j,r in enumerate(a['proof']) if r['rule']=='MP');r['args'][0]=j
 try:check(b)
 except (AssertionError,KeyError,IndexError,ValueError):negative.append(mode)
 else:raise AssertionError(mode)
for j in range(15):
 b=copy.deepcopy(C);del b['templates'][-2]['disequalities'][j]
 try:replay(b)
 except (AssertionError,KeyError,IndexError,ValueError):negative.append('missing_guard_'+str(j))
 else:raise AssertionError(j)
assert time.monotonic()-START<25
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'INDEPENDENT_NOAPP_DIAGONAL_CLASS_PASS','certificate_sha256':CP,'parent_sha256':PP,'note_sha256':hashlib.sha256((M/'native-noapp-diagonal-class-proof.txt').read_bytes()).hexdigest(),'checker_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'result':result,'negative_controls':negative,'elapsed_seconds':time.monotonic()-START,'scope':'Paid diagonal class emptiness and hereditary corollary only; no full row emptiness, converse, U witness or final D/J claim.'}
out=H/'native-noapp-diagonal-class-independent-check.json';assert not out.exists();out.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report,indent=2))
