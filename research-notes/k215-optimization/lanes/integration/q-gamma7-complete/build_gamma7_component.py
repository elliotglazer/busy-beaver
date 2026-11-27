from pathlib import Path

from datetime import datetime,timezone

import ast,copy,hashlib,json,time,sys,traceback

from gamma7_common import setup,HERE,W,E,K,M

START=time.monotonic();MODE=sys.argv[1];assert MODE in ('outer','witness','filter')

OUT=HERE/('native-gamma7-'+MODE+'-certificate.json');REC=HERE/(MODE+'-generation.json');assert not OUT.exists()and not REC.exists()

report={'utc':datetime.now(timezone.utc).isoformat(),'mode':MODE,'producer_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'setup_sha256':hashlib.sha256((HERE/'gamma7_common.py').read_bytes()).hexdigest()}

try:

 g=setup(START);A,B=(g['G0'],g['G1'])if MODE=='outer'else((g['C0'],g['C1'])if MODE=='witness'else(g['F0'],g['F1']))

 if MODE=='filter':

  for f,x,y in [(A,37,38),(B,32,33)]:

   dx,r=g['alla'](f,x);dy,body=g['alla'](r,y);assert dx==g['astD'](x,x+1)and dy==g['astD'](y,y+1)

   lr,rl=g['anda'](body);out,rhs=g['impa'](lr);rhs2,out2=g['impa'](rl);assert out==out2 and rhs==rhs2

   source,parameter=g['anda'](rhs)

   assert g['subst'](out,30,26)==source

   assert g['subst'](g['subst'](out,30,28),x,y)==parameter, 'diagonal parameter App(y,y) must be exact'

 out=g['align_one'](A,B);endpoint=g['I'](g['enc'](A),g['enc'](B));assert g['nodes'][out][2]==endpoint and not g['nodes'][out][3]

 name='canonicalInputPGamma7'+('OuterParametersTo28_29'if MODE=='outer'else('InnerWitnessesTo30_31'if MODE=='witness'else'RetainedFilterToIntermediateFilter'))

 added=g['export'](name,(),out,[list(p)for p in sorted(g['required'](out))])

 defs={k:g['enc'](g[k])for k in ['G0','G1','ULT','PW0','PW1','C0','C1','C2','C3','W0','W1','F0','F1']}

 cert={**g['base'],'format':'native-canonical-input-p-gamma7-'+MODE+'-v1','templates':g['prefix']['templates']+[added],'roots':[name],'definitions':defs,'parent_certificate_sha256':g['PIN'],'canonical_X0_pin':g['XPIN'],'source_U_pin':g['UPIN'],'field_intake_pin':g['DPIN'],'scope':('Exact outer parameter33/34-to28/29 conversion, retaining the entire Gamma7 body.'if MODE=='outer'else('Exact inner witness35/36-to30/31 conversion, retaining all domains and Well/filter fields.'if MODE=='witness'else'Exact full Gamma7 filter implication including both typed member quantifiers, App(source,x,y) AND App(parameter,y,y), and the ordered output App.')),'authoring_caps':{'terms':50000,'proof_dag_nodes':50000,'seconds':25,'serialized_bytes':3145728}}

 assert len(cert['terms'])<50000

 raw=(json.dumps(cert,separators=(',',':'))+'\n').encode();assert len(raw)<3*1048576

 with OUT.open('xb')as f:f.write(raw)

 saved=json.loads(OUT.read_bytes());assert saved['terms'][:len(g['prefix']['terms'])]==g['prefix']['terms']and saved['templates'][:97]==g['prefix']['templates']

 assert not added['parameters']and not added['guards']and all(saved['terms'][a][0]==saved['terms'][b][0]=='NUM'and saved['terms'][a][1]!=saved['terms'][b][1]for a,b in added['disequalities'])

 checker=M/'check-native-library-q218.py';assert hashlib.sha256(checker.read_bytes()).hexdigest()=='b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750';body=[]

 for st in ast.parse(checker.read_text()).body:

  if isinstance(st,ast.Assign)and isinstance(st.targets[0],ast.Tuple):break

  body.append(st)

 env={'__file__':str(checker)};exec(compile(ast.Module(body=body,type_ignores=[]),str(checker),'exec'),env)

 replay=env['ns']['replay'];now=time.monotonic();done,sz,dp,ct=replay(saved);replay_seconds=time.monotonic()-now

 assert len(done)==98 and not ct.get('CODE_ALIAS_R00',0)and time.monotonic()-START<23

 bad=copy.deepcopy(saved);bad['templates'][-1]['disequalities'].pop(0)

 try:replay(bad)

 except(AssertionError,KeyError,IndexError,TypeError,ValueError):negative=['deleted actual native guard']

 else:raise AssertionError('guard deletion accepted')

 report.update(status='SAVED_NATIVE_PASS_PENDING_INDEPENDENT_REVIEW',certificate=OUT.name,certificate_sha256=hashlib.sha256(raw).hexdigest(),export=name,bytes=len(raw),terms=len(saved['terms']),proof_dag_nodes=len(g['nodes']),root_rows=len(added['proof']),guards=len(added['disequalities']),positive_replays=1,negative_controls=negative,replay_seconds=replay_seconds,align_steps=dict(g['steps']),branches=dict(g['branches']),tree_nodes_integer_only=sz[name],tree_depth_integer_only=dp[name],seconds=time.monotonic()-START)

except(AssertionError,RecursionError,MemoryError)as err:

 report.update(status='BOUNDED_STOP_NOT_ACCEPTED',error_type=type(err).__name__,error=str(err),trace=[(f.name,f.lineno)for f in traceback.extract_tb(err.__traceback__)[-4:]],seconds=time.monotonic()-START,candidate_saved=OUT.exists())

 if 'g'in locals():report.update(terms=len(g['terms']),proof_dag_nodes=len(g['nodes']))

assert time.monotonic()-START<25

with REC.open('x',encoding='utf-8')as f:json.dump(report,f,indent=2);f.write('\n')

print(json.dumps(report,indent=2))


