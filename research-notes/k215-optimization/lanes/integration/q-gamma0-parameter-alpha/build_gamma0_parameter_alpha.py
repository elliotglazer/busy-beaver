"""Bounded native Gamma0 parameter alpha, with no whole-clause comparison claim."""
from pathlib import Path
from datetime import datetime,timezone
import ast,copy,hashlib,json,time
START=time.monotonic();HERE=Path(__file__).resolve().parent;W=HERE.parents[2]
E=W/'lanes/equality-seed/full-q-n-calculus';K=W/'lanes/k-schema/viable-alternative';M=W/'lanes/logical-basis/bb195-metatheory'
OUT=HERE/'native-gamma0-parameter-alpha-certificate.json';RECEIPT=HERE/'generation.json'
assert not OUT.exists() and not RECEIPT.exists()
report={'utc':datetime.now(timezone.utc).isoformat(),'task':'exact canonical common Gamma0 outer parameter alpha 33/34 to 28/29','producer_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'status':'STARTED'}
try:
 seed=E/'build_native_canonical_u_input_p_gamma5_outer.py'
 assert hashlib.sha256(seed.read_bytes()).hexdigest()=='b0d0d563f1859a16d02c91278b51c6a9fdec601ad69f34e8fb83bddfc5c84fca'
 source=seed.read_text();cut='\nstart=time.monotonic();out=None;error=None';assert source.count(cut)==1
 # The inspected prefix initializes the existing paid Alpha/Transport library and source syntax only.
 g={'__file__':str(seed)};exec(compile(source.split(cut)[0],str(seed),'exec'),g)
 g['start']=START
 for n in ['base','u','d','x']:
  assert len(g[n]['terms'])<50000
 for p in [K/'native-neighborhood-probe-change-certificate.json',E/'native-canonical-u-existsupport4097-to32-linked-certificate.json',E/'native-canonical-u-four-domain-arrows-certificate.json',K/'x0-full-definition-block-v1.json']:
  assert p.stat().st_size<3*1048576
 A=g['conjuncts'](g['COMMON'])[0]
 assert A==g['subst'](g['parse'](g['x'],7146),31,26)
 assert A[:2]==('Q',33)
 guard,rest=g['impa'](g['subst'](A[2],33,28));assert rest[:2]==('Q',34)
 B=('Q',28,('I',guard,('Q',29,g['subst'](rest[2],34,29))))
 assert A!=B and g['fv'](A)==g['fv'](B)=={1,26}
 assert g['subst'](g['COMMON'],32,27)==g['COMMON']
 assert guard[:2]==('Q',34),'first parameter domain probe must remain independent'
 assert B[2][2][2][1][:2]==('Q',35),'second parameter domain probe must remain independent'
 # Endpoint-only cross-check against the audited exact source readback. This is not a proof premise.
 src=E/'native-canonical-u-input-p-gamma01-parameter-well-certificate.json'
 assert src.stat().st_size<3*1048576
 raw=src.read_bytes();assert hashlib.sha256(raw).hexdigest()=='3a4b63abe90d905b1e22065bd956d9ad968142dd45959f5b1f9e178ec386a375'
 cross=json.loads(raw)
 assert A==g['parse'](cross,cross['definitions']['CommonGamma0'])
 assert B==g['parse'](cross,cross['definitions']['ParameterAlignedGamma0'])
 oldT,oldNode=g['T'],g['node']
 def cappedT(*args):
  assert time.monotonic()-START<20 and len(g['terms'])<50000,'time/term cap'
  return oldT(*args)
 def cappedNode(*args):
  assert time.monotonic()-START<20 and len(g['nodes'])<50000,'time/node cap'
  return oldNode(*args)
 g['T'],g['node']=cappedT,cappedNode
 out=g['align_one'](A,B)
 endpoint=g['I'](g['enc'](A),g['enc'](B))
 assert g['nodes'][out][2]==endpoint and not g['nodes'][out][3]
 name='canonicalInputPGamma0OuterParametersTo28_29'
 added=g['export'](name,(),out,[list(p)for p in sorted(g['required'](out))])
 defs={'CanonicalCommonGamma0':g['enc'](A),'ParameterAlignedGamma0':g['enc'](B),'CanonicalCommonP0':g['enc'](g['COMMON']),'OriginalCanonicalP0_8078':g['enc'](g['cp'][-1]),'CanonicalInputP8084':g['enc'](g['CANP']),'CanonicalC1U9325':g['enc'](g['NEWU'])}
 cert={**g['base'],'format':'native-canonical-input-p-gamma0-parameter-alpha-v1','templates':g['prefix']['templates']+[added],'roots':[name],'definitions':defs,'parent_certificate_sha256':g['PIN'],'canonical_X0_pin':g['XPIN'],'source_U_pin':g['UPIN'],'field_intake_pin':g['DPIN'],'source_intake_pin':'a0e3fad7dd2ec7f5bff5d6b370597bc290d7f5eb5609fcbf691d147ebe01107d','source_positions':{'original_gamma0':7146,'original_p0':8078,'original_input_p':8084,'original_u':9325,'whole_p0_substitution':[31,26],'vacuous_support_substitution':[32,27],'selected_parameter_changes':[[33,28],[34,29]]},'meaning':'Paid native alpha conversion of the two outer parameter binders only, retaining complete canonical Gamma0 body and independent domain probes. No intermediate Gamma0, witness alignment or Well/filter replacement is claimed.','authoring_caps':{'terms':50000,'proof_dag_nodes':50000,'seconds':25,'serialized_bytes':3145728}}
 assert len(cert['terms'])<50000 and time.monotonic()-START<21
 raw=(json.dumps(cert,separators=(',',':'))+'\n').encode();assert len(raw)<3*1048576
 with OUT.open('xb')as f:f.write(raw)
 saved=json.loads(OUT.read_bytes())
 assert saved['terms'][:len(g['prefix']['terms'])]==g['prefix']['terms'] and saved['templates'][:97]==g['prefix']['templates']
 assert saved['templates'][-1]['output']==endpoint and saved['roots']==[name]
 assert not added['parameters'] and not added['guards']
 assert all(saved['terms'][a][0]==saved['terms'][b][0]=='NUM'and saved['terms'][a][1]!=saved['terms'][b][1]for a,b in added['disequalities'])
 p=M/'check-native-library-q218.py';assert hashlib.sha256(p.read_bytes()).hexdigest()=='b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750'
 setup=[]
 for st in ast.parse(p.read_text()).body:
  if isinstance(st,ast.Assign)and isinstance(st.targets[0],ast.Tuple):break
  setup.append(st)
 env={'__file__':str(p)};exec(compile(ast.Module(body=setup,type_ignores=[]),str(p),'exec'),env)
 replay=env['ns']['replay'];replay_start=time.monotonic();done,sz,dp,ct=replay(saved);replay_seconds=time.monotonic()-replay_start
 assert len(done)==98 and not ct.get('CODE_ALIAS_R00',0)
 assert time.monotonic()-START<23
 # One direct native negative control, not merely a metadata mismatch.
 bad=copy.deepcopy(saved);bad['templates'][-1]['disequalities'].pop(0)
 try:replay(bad)
 except(AssertionError,KeyError,IndexError,TypeError,ValueError):negative=['missing first actual native disequality guard']
 else:raise AssertionError('native checker accepted undeclared guard')
 report.update(status='SAVED_NATIVE_PASS_PENDING_INDEPENDENT_REVIEW',certificate=OUT.name,certificate_sha256=hashlib.sha256(raw).hexdigest(),source_setup_sha256=hashlib.sha256(seed.read_bytes()).hexdigest(),parent_pin=g['PIN'],canonical_pin=g['XPIN'],export=name,bytes=len(raw),terms=len(saved['terms']),proof_dag_nodes=len(g['nodes']),root_rows=len(added['proof']),templates=len(done),guards=len(added['disequalities']),free_labels=[1,26],align_steps=dict(g['steps']),branches=dict(g['branches']),tree_nodes_integer_only=sz[name],proof_tree_depth_integer_only=dp[name],positive_replays=1,negative_controls=negative,replay_seconds=replay_seconds,seconds=time.monotonic()-START,scope='Only common canonical Gamma0 to its outer-parameter-aligned version. All downstream field, witness and whole-clause obligations remain open.')
except(AssertionError,RecursionError,MemoryError)as err:
 report.update(status='BOUNDED_STOP_NOT_ACCEPTED',error_type=type(err).__name__,error=str(err),seconds=time.monotonic()-START,candidate_saved=OUT.exists())
 if 'g'in locals():report.update(terms=len(g.get('terms',[])),proof_dag_nodes=len(g.get('nodes',[])))
assert time.monotonic()-START<25
with RECEIPT.open('x',encoding='utf-8')as f:json.dump(report,f,indent=2);f.write('\n')
print(json.dumps(report,indent=2))
