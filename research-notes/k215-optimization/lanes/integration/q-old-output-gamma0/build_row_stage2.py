"""Paid exact old output Gamma0 outer output-row27->22, stage2 only."""
from pathlib import Path
from datetime import datetime,timezone
from collections import Counter
import ast,copy,hashlib,json,time,traceback
HERE=Path(__file__).resolve().parent;W=HERE.parents[2];START=time.monotonic()
E=W/'lanes/equality-seed/full-q-n-calculus';M=W/'lanes/logical-basis/bb195-metatheory'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
assert sha(HERE/'source_stage2_v2.py')=='0b1f7fc7016fac326288b59544018db71cdfcef37fcd0f3a522b46d6410d60f2'
from source_stage2_v2 import read_source
OUT=HERE/'native-old-output-gamma0-row27-to22-certificate.json';REC=HERE/'stage2-generation.json';assert not OUT.exists()and not REC.exists()
prior=1.0+sum(json.loads((HERE/f).read_bytes())['seconds'] for f in ['stage2-source-preflight.json','stage2-source-preflight-v2.json']);report={'utc':datetime.now(timezone.utc).isoformat(),'generator_sha256':sha(Path(__file__)),'source_reader_sha256':sha(HERE/'source_stage2_v2.py'),'prior_bounded_seconds':prior};g={}
def budget():assert prior+time.monotonic()-START<23,'bounded task cap before final saving'
try:
 data,keys,sr=read_source()
 seed=E/'build_native_c2_gamma1_outer_alpha.py';SEED='b6b192d174cda3ea6e4e74155ce9ac589eaee2f1950ebe2db09f65825d615c78';assert sha(seed)==SEED
 text=seed.read_text(encoding='utf-8-sig');g={'__file__':str(seed)};exec(compile(text.split('source=load(')[0],str(seed),'exec'),g);g['start']=START
 oldT,oldnode=g['T'],g['node']
 def cappedT(*args):budget();return oldT(*args)
 def cappednode(*args):budget();return oldnode(*args)
 g.update(T=cappedT,node=cappednode)
 parse,enc,I,fv,sub=[g[x]for x in ['parse','enc','I','fv','subst']]
 d={k:parse(data,data['roots'][k])for k in keys};A=d['Gamma0Stage2Source'];B=d['Gamma0Stage2Target'];required=d['Gamma0Stage2RequiredArrow']
 assert A[0]==B[0]=='I'and A[2]==B[2]==('F',)and A[1][:2]==('Q',27)and B[1][:2]==('Q',22)
 oldnegativebody=A[1][2];assert B[1][2]==sub(oldnegativebody,27,22)and 22 not in g['labs'](oldnegativebody)
 assert required==('I',A,B)and fv(A)==fv(B)=={1,17,20}
 # Alpha pays both quantified directions. The reverse direction is the one
 # required before contraposition of the two negative existential encodings.
 forward,reverse=g['Alpha'](oldnegativebody,27,22)
 assert g['nodes'][reverse][2]==I(enc(B[1]),enc(A[1]))
 proof=g['contra'](reverse);assert g['nodes'][proof][2]==enc(required)and not g['nodes'][proof][3]
 NAME='oldOutputGamma0OutputRow27To22';added=g['export'](NAME,(),proof,[list(x)for x in sorted(g['required'](proof))])
 assert added['disequalities']and not added['parameters']and not added['guards']
 assert all(g['terms'][x][0]==g['terms'][y][0]=='NUM'and g['terms'][x][1]!=g['terms'][y][1]for x,y in added['disequalities'])
 cert={'format':'native-old-output-gamma0-output-row-v1','terms':g['terms'],'templates':g['prefix']['templates']+[added],'roots':[NAME],'source_pin':g['base']['source_pin'],'parent_certificate_sha256':g['PIN'],'source_pins':sr['source_pins'],'source_positions':sr['source_positions'],'definitions':{k:enc(v)for k,v in d.items()},'source_reader_sha256':sha(HERE/'source_stage2_v2.py'),'paid_construction':'Native Alpha on the negated D/Well/full-filter body; actual reverse quantified proof followed by native contraposition. No alpha or substitution metadata inference.','changed_lexical_binder':[27,22],'free_labels':[1,17,20],'meaning':'Exact ExD27 ExD23(Well27,23 AND F27,20) -> ExD22 ExD23(Well22,23 AND F22,20), where F_r,20=AllD6 AllD7(App_r iff (App17 AND App20)). Both domain guards, support23, outside App17 and positive App20 remain present. Only bound output-row occurrences change27 to22.','scope':'Only old-output Gamma0 output-row existential stage2. Standalone proof does not consume or claim stage1. No full Gamma0, P0, old PT, U, theory, machine or kernel claim.'}
 assert cert['templates'][:97]==g['prefix']['templates']and cert['terms'][:len(g['prefix']['terms'])]==g['prefix']['terms']
 assert len(cert['terms'])<50000 and len(g['nodes'])<50000
 checker=M/'check-native-library-q218.py';CP='b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750';assert sha(checker)==CP
 setup=[]
 for st in ast.parse(checker.read_text()).body:
  if isinstance(st,ast.Assign)and isinstance(st.targets[0],ast.Tuple):break
  setup.append(st)
 env={'__file__':str(checker)};exec(compile(ast.Module(body=setup,type_ignores=[]),str(checker),'exec'),env);replay=env['ns']['replay']
 budget();before=time.monotonic();done,_,_,counts=replay(cert);positive_seconds=time.monotonic()-before;assert not counts.get('CODE_ALIAS_R00',0)
 # Consume the actual exported native rows and follow all transitive CALLs.
 todo=[(NAME,added['endpoint'])];reached=set()
 while todo:
  key=todo.pop()
  if key in reached:continue
  reached.add(key);name,j=key;row=done[name]['proof'][j];rule,args=row['rule'],row['args']
  if rule=='MP':todo.extend((name,k)for k in args)
  elif rule=='GEN':todo.append((name,args[1]))
  elif rule=='CALL':todo.append((args[0],done[args[0]]['endpoint']))
 assert sum(name==NAME for name,j in reached)==len(added['proof'])
 negatives=[]
 def reject(label,edit,native=True):
  budget();bad=copy.deepcopy(cert);edit(bad)
  try:
   if native:replay(bad)
   else:
    assert bad['definitions']==cert['definitions']and bad['templates'][:97]==g['prefix']['templates']and bad['source_pins']==sr['source_pins']
  except(AssertionError,KeyError,ValueError,TypeError,IndexError):negatives.append(label)
  else:raise AssertionError('mutation accepted '+label)
 reject('required actual native freshness guard deleted',lambda c:c['templates'][-1]['disequalities'].pop(0))
 reject('unpaid alpha rule',lambda c:c['templates'][-1]['proof'][0].__setitem__('rule','ALPHA'))
 reject('unpaid substitution rule',lambda c:c['templates'][-1]['proof'][0].__setitem__('rule','SUBST'))
 opposite=I(enc(B),enc(A))
 reject('opposite endpoint',lambda c:c['templates'][-1].__setitem__('output',opposite))
 def futuremp(c):
  rows=c['templates'][-1]['proof'];j=next(i for i,r in enumerate(rows)if r['rule']=='MP');rows[j]['args'][0]=j
 reject('future MP input',futuremp)
 def futuregen(c):
  rows=c['templates'][-1]['proof'];j=next(i for i,r in enumerate(rows)if r['rule']=='GEN');rows[j]['args'][1]=j
 reject('future GEN input',futuregen)
 reject('target only overclaim',lambda c:c['templates'][-1].__setitem__('output',c['definitions']['Gamma0Stage2Target']))
 reject('definition drops full source filter',lambda c:c['definitions'].__setitem__('Gamma0Stage2Source',c['definitions']['Gamma0TargetOutputWell']),False)
 reject('source pin changed',lambda c:c['source_pins'].__setitem__('raw_C1','0'*64),False)
 budget();raw=(json.dumps(cert,separators=(',',':'))+'\n').encode();assert len(raw)<3*1048576 and len(cert['terms'])<50000
 OUT.open('xb').write(raw)
 report.update(status='NATIVE_GAMMA0_OUTPUT_ROW_PASS_PENDING_INDEPENDENT_REVIEW',certificate=OUT.name,certificate_sha256=hashlib.sha256(raw).hexdigest(),bytes=len(raw),terms=len(cert['terms']),internal_proof_nodes=len(g['nodes']),export=NAME,root_rows=len(added['proof']),reachable_root_rows=sum(n==NAME for n,j in reached),reachable_rows_including_native_dependencies=len(reached),reached_native_templates=sorted({n for n,j in reached}),required_disequalities=len(added['disequalities']),native_templates_replayed=len(done),positive_replay_seconds=positive_seconds,negative_controls=negatives,endpoint_free_labels=[1,17,20],source_reconstruction=sr,checker_path=str(checker.relative_to(W)).replace('\\','/'),checker_sha256=CP,builder_seed_path=str(seed.relative_to(W)).replace('\\','/'),builder_seed_sha256=SEED,primitive_counts=dict(counts),scope=cert['scope'])
except Exception as e:
 report.update(status='BOUNDED_STOP_NO_NEW_ACCEPTED_COMPONENT',error=repr(e),traceback=traceback.format_exc(limit=5),saved=OUT.exists(),terms=len(g.get('terms',[])),internal_proof_nodes=len(g.get('nodes',[])))
report['seconds']=time.monotonic()-START;report['aggregate_bounded_seconds']=prior+report['seconds']
assert report['aggregate_bounded_seconds']<25
REC.open('x',encoding='utf-8').write(json.dumps(report,indent=2)+'\n')
print(json.dumps({k:v for k,v in report.items()if k not in('reached_native_templates','primitive_counts')},indent=2))
