"""Independent source-matched native audit of the two enclosing P binder steps."""
from pathlib import Path
from datetime import datetime,timezone
from collections import Counter
import ast,copy,hashlib,json,time
W=Path(__file__).resolve().parents[1];START=time.monotonic()
OUT=W/'review/q-input-p-outer-review-20261119.json';assert not OUT.exists()
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
SOURCE=W/'lanes/integration/q-input-p-well-independent-review/review.py'
assert sha(SOURCE)=='7d5064bd947117e3d4017ead0b63ced432cd91a1b9220bb94111c5837c1f733b'
# Reuse only the independently reviewed full-source reconstruction, stopping
# before any Well candidate checking or proof replay. No producer is executed.
source=SOURCE.read_text();cut=" par,base,c=(docs[k]for k in('parent','base','candidate'))"
assert source.count(cut)==1
source=source.split(cut)[0]+'\nexcept Exception: raise\n'
source=source.replace("OUT=HERE/'review.json'", "OUT=W/'review/q-input-p-outer-review-20261119.json'")
g={'__file__':str(SOURCE)};exec(compile(source,str(SOURCE),'exec'),g)
P,first,aligned,I,reader,qread,pair=(g[k]for k in['P','first','aligned','I','reader','qread','pair'])
_,body=qread(first);d,inner=pair(body)
_,body=qread(aligned);d2,after=pair(body);assert d==d2
expected_defs={'CanonicalInputP8084':P,'FirstOuterAlignedP':first,'BothOuterAlignedP':aligned,'SecondOuterBefore':inner,'SecondOuterAfter':after}
par=g['docs']['parent'];inputs=g['inputs'];negative=[]
spec={
 'first':('lanes/integration/q-input-p-outer/native-input-p-outer-first-v2-certificate.json','695220cb721324e88e548d155bec441d46a335a9dcee8adc685fe8b5b743d7d3',{'canonicalInputPFirstOuterAlignment':I(P,first)}),
 'second':('lanes/integration/q-input-p-outer/native-input-p-outer-second-certificate.json','54da3fefab400aa9fe2e436cb93fc52cd47fe0195d96be54ee2f7ad8ddb36022',{'canonicalInputPSecondOuterInnerAlignment':I(inner,after),'canonicalInputPSecondOuterFullAlignment':I(first,aligned)})}
certs={}
for key,(path,pin,wants)in spec.items():
 p=W/path;assert sha(p)==pin and p.stat().st_size<3*1048576
 c=json.loads(p.read_text());assert len(c['terms'])<50000;certs[key]=c
 inputs['outer_'+key]={'path':path,'sha256':pin,'bytes':p.stat().st_size,'terms':len(c['terms'])}
def check_source(key,c):
 get=reader(c);wants=spec[key][2]
 assert c['source_pin']=='70cfd2c7fb18e49ac47d0e2ce9b578f4d3ef69943a8bad1efd72d167cea5ddfd'
 assert c['parent_certificate_sha256']==inputs['parent']['sha256']
 assert c['canonical_X0_pin']==inputs['canonical']['sha256']and c['enclosing_intake_pin']==inputs['intake']['sha256']
 assert c['source_positions']=={'canonical_root':9457,'canonical_u':9325,'canonical_input_p':8084}
 assert c['templates'][:97]==par['templates']and c['terms'][:len(par['terms'])]==par['terms']
 assert c['roots']==list(wants)and len(c['templates'])==97+len(wants)
 assert {k:get(j)for k,j in c['definitions'].items()}==expected_defs
 assert c['retained_domain_probes']==([[26,32],[32,33]]if key=='first'else[[26,32],[27,33]])
 assert c['outer_changes']==([[31,26]]if key=='first'else[[32,27]])
 for r in c['templates'][97:]:
  assert r['name']in wants and not r['parameters']and not r['guards']
  assert get(r['output'])==wants[r['name']]==get(r['proof'][r['endpoint']]['formula'])
  assert len(r['disequalities'])==37
  assert all(c['terms'][a][0]==c['terms'][b][0]=='NUM'and c['terms'][a][1]!=c['terms'][b][1]for a,b in r['disequalities'])
 return True
for key,c in certs.items():check_source(key,c)
old=W/'lanes/integration/q-input-p-outer/native-input-p-outer-first-certificate.json'
assert sha(old)=='49e1f6d9bd408a999c0577e6836d952cba103d65a0fc6db1c78ba709ed229a5a'
prior=json.loads(old.read_text())
for k in ['terms','templates','roots']:assert prior[k]==certs['first'][k]
checker=g['PINS']['checker'][0];setup=[]
for st in ast.parse(checker.read_text()).body:
 if isinstance(st,ast.Assign)and isinstance(st.targets[0],ast.Tuple):break
 setup.append(st)
env={'__file__':str(checker)};exec(compile(ast.Module(body=setup,type_ignores=[]),str(checker),'exec'),env)
replay=env['ns']['replay'];metrics={}
for key,c in [('parent',par),*certs.items()]:
 t=time.monotonic();done,sz,depth,counts=replay(c);assert not counts.get('CODE_ALIAS_R00',0)
 metrics[key]={'templates':len(done),'seconds':time.monotonic()-t}
 if key=='parent':continue
 seen=set();todo=[(n,done[n]['endpoint'])for n in spec[key][2]];primitives=Counter();calls=Counter()
 while todo:
  n,j=todo.pop()
  if(n,j)in seen:continue
  seen.add((n,j));r=done[n]['proof'][j];rule,args=r['rule'],r['args']
  if rule=='CALL':calls[args[0]]+=1;todo.append((args[0],done[args[0]]['endpoint']))
  elif rule=='MP':todo.extend((n,a)for a in args)
  elif rule=='GEN':todo.append((n,args[1]))
  else:primitives[rule]+=1
 assert set(primitives)<={'R8','H1','H2','H3','H4','H5','H6','SYM','GATE_Q218'}
 reach={n:sum(nn==n for nn,j in seen)for n in spec[key][2]}
 assert all(reach[n]==len(done[n]['proof'])for n in reach)
 if key=='second':assert calls['canonicalInputPSecondOuterInnerAlignment']>0
 metrics[key].update(root_rows=reach,reachable_rows=len(seen),primitives=dict(primitives),calls=dict(calls))
def rejects(label,fn):
 try:fn()
 except(AssertionError,KeyError,ValueError,IndexError,TypeError):negative.append(label)
 else:raise AssertionError('accepted invalid '+label)
for key,c in certs.items():
 q=copy.deepcopy(c);q['definitions']['BothOuterAlignedP']=q['definitions']['CanonicalInputP8084']
 rejects(key+' wrong full source interface',lambda:check_source(key,q))
 q=copy.deepcopy(c);q['retained_domain_probes'][0][1]=2
 rejects(key+' prematurely converted outer domain',lambda:check_source(key,q))
 q=copy.deepcopy(c);q['templates'][-1]['output']=q['definitions']['BothOuterAlignedP']
 rejects(key+' unconditional aligned P',lambda:check_source(key,q))
 q=copy.deepcopy(c);q['templates'][97]['disequalities'].pop(0)
 rejects(key+' required native guard removed',lambda:replay(q))
 q=copy.deepcopy(c);q['templates'][97]['proof'][0]['rule']='SUBST'
 rejects(key+' unpaid raw substitution',lambda:replay(q))
 q=copy.deepcopy(c);r=next(r for r in q['templates'][97]['proof']if r['rule']=='MP');r['args'][0]=len(q['templates'][97]['proof'])
 rejects(key+' future MP premise',lambda:replay(q))
assert time.monotonic()-START<25
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'INDEPENDENT_OUTER_P_SOURCE_NATIVE_CONSUMPTION_PASS','reviewer_sha256':sha(Path(__file__)),'source_reconstruction_reviewer_sha256':sha(SOURCE),'inputs':inputs,'exact_source_definitions':list(expected_defs),'free_outer_formulas':{n:sorted(g['free'](j))for n,j in expected_defs.items()},'replays':metrics,'negative_controls':negative,'first_metadata_correction_proof_unchanged':True,'metadata_findings':['Both certificates retain an inherited meaning string about Nb100/Nb4096. It is unrelated descriptive text, not a proof input; actual roots, formulas and complete source interfaces were independently checked.'],'elapsed_seconds':time.monotonic()-START,'scope':'Exact first and second outer binder alignments only. All full P bodies retained. No guard conversion, whole input-P closure, intended-theory calibration or kernel theorem.'}
with OUT.open('x',encoding='utf8')as f:json.dump(report,f,indent=2);f.write('\n')
print(json.dumps({'status':report['status'],'seconds':report['elapsed_seconds'],'negative_controls':len(negative),'metrics':{k:{x:y for x,y in v.items()if x not in['calls','primitives']}for k,v in metrics.items()},'receipt_sha256':sha(OUT)}))
