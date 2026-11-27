"""Fresh native component proofs for the exact output-P clause."""
from pathlib import Path
from datetime import datetime,timezone
import ast,copy,hashlib,json,time,sys,traceback
from output_common import setup,HERE,W,E,K,M,INDEX,KEYS
START=time.monotonic();mode=sys.argv[1];assert mode in('outer','witness','parameter_well','output_well','filter')
OUT=HERE/('native-output-gamma'+str(INDEX)+'-'+mode+'-certificate.json');REC=HERE/(mode+'-generation.json');assert not OUT.exists()and not REC.exists()
prior=sum(json.loads(p.read_text())['seconds']for p in HERE.glob('*-generation.json'))
report={'utc':datetime.now(timezone.utc).isoformat(),'clause_index':INDEX,'mode':mode,'producer_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'source_setup_sha256':hashlib.sha256((HERE/'output_common.py').read_bytes()).hexdigest()}
try:
 g=setup(START);a,b={'outer':('Zp','Z'),'witness':('Ca','Cc'),'parameter_well':('PWc','PWi'),'output_well':('Wi','Wc'),'filter':('Fi','Fc')}[mode]
 root=g['align_one'](g[a],g[b]);assert g['nodes'][root][2]==g['I'](g['enc'](g[a]),g['enc'](g[b]))and not g['nodes'][root][3]
 name='canonicalOutputPGamma'+str(INDEX)+'_'+mode
 added=g['export'](name,(),root,[list(q)for q in sorted(g['required'](root))])
 cert={**g['base'],'format':'native-output-p-gamma'+str(INDEX)+'-'+mode+'-v1','templates':g['prefix']['templates']+[added],'roots':[name],'definitions':{k:g['enc'](g[k])for k in KEYS},'parent_certificate_sha256':g['PIN'],'canonical_X0_pin':g['XPIN'],'source_U_pin':g['UPIN'],'field_intake_pin':g['DPIN'],'source_positions':g['source_positions'],'meaning':'Fresh exact native output-P Gamma'+str(INDEX)+' '+mode+' implication; full source formulas rebuilt from U/P ancestry.','scope':'One component of intermediate output-P clause to exact canonical clause; no whole P or machine claim.'}
 assert len(cert['terms'])<50000;raw=(json.dumps(cert,separators=(',',':'))+'\n').encode();assert len(raw)<3*1048576
 with OUT.open('xb')as f:f.write(raw)
 saved=json.loads(OUT.read_bytes());assert saved['terms'][:len(g['prefix']['terms'])]==g['prefix']['terms']and saved['templates'][:97]==g['prefix']['templates']
 assert not added['parameters']and not added['guards']and all(saved['terms'][u][0]==saved['terms'][v][0]=='NUM'and saved['terms'][u][1]!=saved['terms'][v][1]for u,v in added['disequalities'])
 checker=M/'check-native-library-q218.py';assert hashlib.sha256(checker.read_bytes()).hexdigest()=='b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750';body=[]
 for st in ast.parse(checker.read_text()).body:
  if isinstance(st,ast.Assign)and isinstance(st.targets[0],ast.Tuple):break
  body.append(st)
 env={'__file__':str(checker)};exec(compile(ast.Module(body=body,type_ignores=[]),str(checker),'exec'),env);replay=env['ns']['replay']
 now=time.monotonic();done,sz,dp,ct=replay(saved);duration=time.monotonic()-now;assert len(done)==98 and not ct.get('CODE_ALIAS_R00',0)
 bad=copy.deepcopy(saved);bad['templates'][-1]['disequalities'].pop(0)
 try:replay(bad)
 except(AssertionError,KeyError,IndexError,TypeError,ValueError):pass
 else:raise AssertionError('missing required guard accepted')
 report.update(status='OUTPUT_GAMMA'+str(INDEX)+'_COMPONENT_SAVED_NATIVE_PASS',certificate=OUT.name,certificate_sha256=hashlib.sha256(raw).hexdigest(),export=name,bytes=len(raw),terms=len(cert['terms']),root_rows=len(added['proof']),guards=len(added['disequalities']),native_seconds=duration,seconds=time.monotonic()-START,negative_control='actual native guard deletion rejected')
except(AssertionError,MemoryError,RecursionError)as ex:
 report.update(status='BOUNDED_STOP_NOT_ACCEPTED',error=str(ex),trace=[(x.name,x.lineno)for x in traceback.extract_tb(ex.__traceback__)[-4:]],seconds=time.monotonic()-START,candidate_saved=OUT.exists())
assert prior+time.monotonic()-START<22
with REC.open('x',encoding='utf-8')as f:json.dump(report,f,indent=2);f.write('\n')
print(json.dumps(report))
