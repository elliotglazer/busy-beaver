"""Fresh exact native components for intermediate output-P Gamma10 to canonical Gamma10."""
from pathlib import Path
from datetime import datetime,timezone
import ast,copy,hashlib,json,time,sys,traceback
from source import source,HERE,W,E,K,M
START=time.monotonic();MODE=sys.argv[1]
MODES={'outer':('G1','G0'),'second':('S1','S0'),'witness':('C1','C0'),'member':('Fa','F0'),'out_forward':('AO0','AO1'),'out_reverse':('AO1','AO0'),'source_forward':('AS0','AS1'),'source_reverse':('AS1','AS0'),'exists_forward':('EX0','EX1'),'exists_reverse':('EX1','EX0'),'first_well':('WA0','WA1'),'second_well':('WB0','WB1'),'output_well':('W1','W0')}
MODES={k:MODES[k]for k in ['outer','second','witness','member','exists_forward','exists_reverse']}
assert MODE in MODES
OUT=HERE/('native-output-gamma10-'+MODE+'-certificate.json');REC=HERE/(MODE+'-generation.json');assert not OUT.exists()and not REC.exists()
prior=1+json.loads((HERE/'source-preflight.json').read_text())['seconds']+json.loads((HERE/'reuse-preflight.json').read_text())['seconds']+sum(json.loads(p.read_text())['seconds']for p in HERE.glob('*-generation.json'))
assert prior<20
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
r={'mode':MODE,'producer_sha256':sha(Path(__file__)),'source_reconstructor_sha256':sha(HERE/'source.py'),'prior_seconds':prior};g={}
try:
 defs,meta=source()
 seed=E/'build_native_c2_gamma1_outer_alpha.py';assert sha(seed)=='b6b192d174cda3ea6e4e74155ce9ac589eaee2f1950ebe2db09f65825d615c78';text=seed.read_text(encoding='utf-8-sig')
 g={'__file__':str(seed)};exec(compile(text.split('source=load(')[0],str(seed),'exec'),g)
 funcs=[n for n in ast.parse(text).body if isinstance(n,ast.FunctionDef)and n.name=='align_one'];exec(compile(ast.Module(body=funcs,type_ignores=[]),str(seed),'exec'),g)
 g['start']=START;oldT,oldnode=g['T'],g['node']
 def capT(*a):assert prior+time.monotonic()-START<22;return oldT(*a)
 def capnode(*a):assert prior+time.monotonic()-START<22;return oldnode(*a)
 g.update(T=capT,node=capnode)
 an,bn=MODES[MODE];A,B=defs[an],defs[bn]
 n=g['align_one'](A,B);assert g['nodes'][n][2]==g['I'](g['enc'](A),g['enc'](B))and not g['nodes'][n][3]
 name='outputPGamma10_'+MODE;added=g['export'](name,(),n,[list(p)for p in sorted(g['required'](n))])
 c={'format':'native-output-p-gamma10-'+MODE+'-v1','terms':g['terms'],'templates':g['prefix']['templates']+[added],'source_pin':g['base']['source_pin'],'roots':[name],'definitions':{k:g['enc'](v)for k,v in defs.items()},'component_endpoints':[an,bn],'parent_certificate_sha256':g['PIN'],'output_p_intake_pin':meta['intake_sha256'],'canonical_X0_pin':meta['canonical_X0_pin'],'source_U_pin':meta['source_U_pin'],'field_intake_pin':meta['field_intake_pin'],'source_positions':meta['source_positions'],'meaning':'Exact fresh native component for output-P Gamma10: intermediate2887 to canonical9256 after whole P0 substitution33->28. Preserves source App outside Nb(x,y) AND exists z A(x,z) AND B(x,z); same output witnesses and all typed guards. Component direction is explicitly given by component_endpoints.','scope':'Only this component of output-P Gamma10. No input-P proof is renamed or reversed by assumption. No full P0/P/U, kernel or machine theorem.'}
 assert len(c['terms'])<50000;raw=(json.dumps(c,separators=(',',':'))+'\n').encode();assert len(raw)<3*1048576
 checker=M/'check-native-library-q218.py';assert sha(checker)=='b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750';body=[]
 for st in ast.parse(checker.read_text()).body:
  if isinstance(st,ast.Assign)and isinstance(st.targets[0],ast.Tuple):break
  body.append(st)
 env={'__file__':str(checker)};exec(compile(ast.Module(body=body,type_ignores=[]),str(checker),'exec'),env);replay=env['ns']['replay']
 done,sz,dp,ct=replay(c);assert len(done)==98 and not ct.get('CODE_ALIAS_R00',0)
 bad=copy.deepcopy(c);bad['templates'][-1]['disequalities'].pop(0)
 try:replay(bad)
 except (AssertionError,KeyError,IndexError,TypeError,ValueError):neg=['actual native guard deletion rejected']
 else:raise AssertionError('native guard mutation accepted')
 with OUT.open('xb')as f:f.write(raw)
 r.update(status='NATIVE_COMPONENT_PASS_PENDING_REVIEW',sha256=sha(OUT),certificate=OUT.name,export=name,bytes=len(raw),terms=len(c['terms']),rows=len(added['proof']),guards=len(added['disequalities']),endpoints=[an,bn],negative_controls=neg)
except (AssertionError,RecursionError,MemoryError)as err:r.update(status='BOUNDED_STOP_NO_PROOF',error=str(err),error_type=type(err).__name__,trace=[(t.name,t.lineno)for t in traceback.extract_tb(err.__traceback__)[-5:]],terms=len(g.get('terms',[])),nodes=len(g.get('nodes',[])))
r['seconds']=time.monotonic()-START;r['aggregate_seconds']=prior+r['seconds'];assert r['aggregate_seconds']<25
with REC.open('x',encoding='utf-8')as f:json.dump(r,f,indent=2);f.write('\n')
print(json.dumps(r))
if r['status']!='NATIVE_COMPONENT_PASS_PENDING_REVIEW':raise SystemExit(1)
