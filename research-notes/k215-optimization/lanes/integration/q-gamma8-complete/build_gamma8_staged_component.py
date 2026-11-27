from pathlib import Path
from datetime import datetime,timezone
import ast,copy,hashlib,json,time,sys,traceback
from gamma8_staged_common import setup,HERE,W,E,K,M
START=time.monotonic();MODE=sys.argv[1]
MODES={'member':('F0','Fa'),'out_forward':('AO0','AO1'),'out_reverse':('AO1','AO0'),'source_forward':('AS0','AS1'),'source_reverse':('AS1','AS0'),'exists_forward':('EX0','EX1'),'exists_reverse':('EX1','EX0')}
assert MODE in MODES
OUT=HERE/('native-gamma8-'+MODE+'-certificate.json');REC=HERE/(MODE+'-generation.json')
assert not OUT.exists()and not REC.exists()
prior=1.0+sum(json.loads(p.read_bytes())['seconds']for p in HERE.glob('*-generation.json'))
assert prior<18
report={'utc':datetime.now(timezone.utc).isoformat(),'mode':MODE,'producer_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'setup_sha256':hashlib.sha256((HERE/'gamma8_staged_common.py').read_bytes()).hexdigest(),'prior_seconds':prior}
try:
 g=setup(START);an,bn=MODES[MODE];A,B=g[an],g[bn]
 node=g['align_one'](A,B);output=g['I'](g['enc'](A),g['enc'](B))
 assert g['nodes'][node][2]==output and not g['nodes'][node][3]
 name='canonicalInputPGamma8_'+MODE
 added=g['export'](name,(),node,[list(p)for p in sorted(g['required'](node))])
 defs={n:g['enc'](g[n])for n in g['definition_names']}
 cert={**g['base'],'format':'native-canonical-input-p-gamma8-'+MODE+'-v1','templates':g['prefix']['templates']+[added],'roots':[name],'definitions':defs,'parent_certificate_sha256':g['PIN'],'canonical_X0_pin':g['XPIN'],'source_U_pin':g['UPIN'],'field_intake_pin':g['DPIN'],'source_positions':{'clause_index':8,'original_gamma8':7886,'target_gamma8':1644,'original_p0':8078,'target_p0':1836,'whole_substitution':[31,26]},'component_endpoints':[an,bn],'meaning':'Native Gamma8 component for exact clause7886 to1644, preserving the neighborhood factor and exists z with A(z,z) and B(z,y).','scope':'Exact native component of Gamma8; full neighborhood and existential-edge matrix and original fields retained.'}
 assert len(cert['terms'])<50000
 raw=(json.dumps(cert,separators=(',',':'))+'\n').encode();assert len(raw)<3*1048576
 with OUT.open('xb')as f:f.write(raw)
 saved=json.loads(OUT.read_bytes())
 assert saved['templates'][:97]==g['prefix']['templates']and saved['terms'][:len(g['prefix']['terms'])]==g['prefix']['terms']
 assert not added['parameters']and not added['guards']
 assert all(saved['terms'][a][0]==saved['terms'][b][0]=='NUM'and saved['terms'][a][1]!=saved['terms'][b][1]for a,b in added['disequalities'])
 checker=M/'check-native-library-q218.py';assert hashlib.sha256(checker.read_bytes()).hexdigest()=='b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750'
 body=[]
 for st in ast.parse(checker.read_text()).body:
  if isinstance(st,ast.Assign)and isinstance(st.targets[0],ast.Tuple):break
  body.append(st)
 env={'__file__':str(checker)};exec(compile(ast.Module(body=body,type_ignores=[]),str(checker),'exec'),env)
 replay=env['ns']['replay'];t=time.monotonic();done,sz,dep,ct=replay(saved);rtime=time.monotonic()-t
 assert len(done)==98 and not ct.get('CODE_ALIAS_R00',0)
 bad=copy.deepcopy(saved);bad['templates'][-1]['disequalities'].pop(0)
 try:replay(bad)
 except(AssertionError,KeyError,IndexError,TypeError,ValueError):negative=['actual native guard deletion']
 else:raise AssertionError('native mutation accepted')
 report.update(status='NATIVE_COMPONENT_PASS_PENDING_INDEPENDENT_REVIEW',certificate_sha256=hashlib.sha256(raw).hexdigest(),certificate=OUT.name,export=name,endpoints=[an,bn],bytes=len(raw),terms=len(saved['terms']),root_rows=len(added['proof']),guards=len(added['disequalities']),filter_roles=g['filter_roles'],negative_controls=negative,replay_seconds=rtime,seconds=time.monotonic()-START)
except(AssertionError,RecursionError,MemoryError)as err:
 report.update(status='BOUNDED_STOP_NOT_ACCEPTED',error_type=type(err).__name__,error=str(err),trace=[(f.name,f.lineno)for f in traceback.extract_tb(err.__traceback__)[-4:]],candidate_saved=OUT.exists(),seconds=time.monotonic()-START)
assert prior+time.monotonic()-START<25
with REC.open('x',encoding='utf-8')as f:json.dump(report,f,indent=2);f.write('\n')
print(json.dumps(report,indent=2))
