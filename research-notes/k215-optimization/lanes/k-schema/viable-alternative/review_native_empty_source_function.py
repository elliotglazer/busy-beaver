"""Independent empty-source range/function audit; compact native proof only."""
from pathlib import Path
from datetime import datetime,timezone
from functools import lru_cache
from collections import Counter
import copy,hashlib,json
H=Path(__file__).resolve().parent;W=H.parents[2];M=W/'lanes/logical-basis/bb195-metatheory';E=W/'lanes/equality-seed/full-q-n-calculus'
reader=H/'review_native_empty_bijection.py';assert hashlib.sha256(reader.read_bytes()).hexdigest()=='ef0a13e27cf9029133782d00f201391a447ef3adfb637b70e396f404ebd14fe1'
env={'__file__':str(reader)};exec(compile(reader.read_text().split('result=check(C);negative=[]')[0],str(reader),'exec'),env)
P=env['C'];env['check'](P);replay=env['replay']
CP='ae6510449e239887c2f73a86e60234afdbc3ae6c6fbcab88173b5ad21ab559d7';PP='1e6569cbc2f0de5d053c8e38c482e37e9f1c42b85e7f86184ec407bf14c048cc'
raw=(M/'native-empty-source-function-certificate.json').read_bytes();assert hashlib.sha256(raw).hexdigest()==CP;C=json.loads(raw)
NP='f9389de5f89a345feebbbfe53cafc5ae28070a12e2041cf565f51e1f963885e0';assert hashlib.sha256((M/'native-empty-source-function-proof.txt').read_bytes()).hexdigest()==NP

def check(c):
 assert c['parent_certificate_sha256']==PP and c['templates'][:110]==P['templates']
 assert c['terms'][:len(P['terms'])]==P['terms'] and len(c['templates'])==112
 assert c['definitions']==P['definitions'] and c['labels']==P['labels']
 ts=c['terms'];pool={tuple(t):j for j,t in enumerate(ts)};num=lambda n:pool['NUM',n];I=lambda a,b:pool['I',a,b]
 defs=c['definitions'];empty=defs['EmptyClass_X'];ran=defs['Range_fXY'];fun=defs['Fun_fXY'];noapp=defs['NoApp']
 names=['emptyClassForcesRangeGraphEmptyFixed','emptyClassForcesFunctionGraphEmptyFixed']
 assert c['roots']==names
 guardset={frozenset((num(7),num(x))) for x in (1,2,5,6,8,9,10,11,100)}
 for sc,name,formula in zip(c['templates'][-2:],names,[I(empty,I(ran,noapp)),I(empty,I(fun,noapp))]):
  assert sc['name']==name and sc['output']==formula and not(sc['parameters'] or sc['guards'])
  assert len(sc['disequalities'])==9 and {frozenset(p) for p in sc['disequalities']}==guardset
  assert all(ts[a][1]!=ts[b][1] for a,b in sc['disequalities'])
 @lru_cache(None)
 def fv(j):
  t=ts[j]
  if t[0]=='NUM':assert t[1]==1;return frozenset()
  if t[0]=='I':return fv(t[1])|fv(t[2])
  if t[0]=='R':return frozenset(ts[a][1] for a in t[1:])
  assert t[0]=='Q';return fv(t[2])-{ts[t[1]][1]}
 assert fv(empty)=={1,11} and fv(ran)=={1,3,11,12} and fv(noapp)=={1,3}
 assert all(fv(sc['output'])=={1,3,11,12} for sc in c['templates'][-2:])
 done,sizes,depths,counts=replay(c)
 reached=set();rules=set()
 def visit(name,j):
  if (name,j) in reached:return
  reached.add((name,j));r=done[name]['proof'][j];kind=r['rule']
  if kind=='CALL':visit(r['args'][0],done[r['args'][0]]['endpoint'])
  else:
   rules.add(kind)
   if kind=='MP':
    for i in r['args']:visit(name,i)
   if kind=='GEN':visit(name,r['args'][1])
 visit(names[-1],done[names[-1]]['endpoint'])
 assert not {'asDomainEmptyAxiom','asDomainNonempty','emptySupportedPRelationExistsFixed'}&{s for s,j in reached}
 return {'templates':len(done),'terms':len(ts),'guard_labels':[1,2,5,6,8,9,10,11,100],'roots':{n:{'rows':len(done[n]['proof']),'tree_nodes':sizes[n],'tree_depth':depths[n],'rules':dict(Counter(r['rule'] for r in done[n]['proof']))} for n in names},'reachable_rules':sorted(rules),'free_labels':[1,3,11,12]}
result=check(C);negative=[]
for mode in ('drop_empty','drop_range','wrong_source_class','wrong_range_definition','wrong_Fun_projection','wrong_GEN','open_HYP','self_MP'):
 b=copy.deepcopy(C);ts=b['terms'];p={tuple(t):i for i,t in enumerate(ts)};a=b['templates'][-2];z=b['templates'][-1]
 if mode=='drop_empty':a['output']=ts[a['output']][2]
 elif mode=='drop_range':
  old=ts[a['output']];inner=ts[old[2]];ts.append(['I',old[1],inner[2]]);a['output']=len(ts)-1
 elif mode=='wrong_source_class':b['definitions']['EmptyClass_X']=b['definitions']['EmptyClass_Y']
 elif mode=='wrong_range_definition':b['definitions']['Range_fXY']=b['definitions']['TotalUnique_fX']
 elif mode=='wrong_Fun_projection':z['output']=a['output']
 elif mode=='wrong_GEN':next(r for r in a['proof'] if r['rule']=='GEN' and r['args'][0]==p['NUM',6])['args'][0]=p['NUM',7]
 elif mode=='open_HYP':a['proof'][0]['rule']='HYP'
 else:
  j,r=next((j,r) for j,r in enumerate(a['proof']) if r['rule']=='MP');r['args'][0]=j
 try:check(b)
 except (AssertionError,KeyError,IndexError,ValueError):negative.append(mode)
 else:raise AssertionError(mode)
for j in range(9):
 b=copy.deepcopy(C);del b['templates'][-2]['disequalities'][j]
 try:replay(b)
 except (AssertionError,KeyError,IndexError,ValueError):negative.append('missing_guard_'+str(j))
 else:raise AssertionError(j)
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'INDEPENDENT_EMPTY_SOURCE_FUNCTION_PASS','certificate_sha256':CP,'note_sha256':NP,'parent_sha256':PP,'checker_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'result':result,'negative_controls':negative,'scope':'Conditional graph emptiness only. No new typed graph witness, X0/cardinal-D/J/Zero or kernel theorem.'}
out=H/'native-empty-source-function-independent-check.json';assert not out.exists();out.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report,indent=2))
