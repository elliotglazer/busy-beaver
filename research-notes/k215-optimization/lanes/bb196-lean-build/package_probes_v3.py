from pathlib import Path
import json,base64,hashlib
H=Path(__file__).resolve().parent;root=H.parent.parent
common=(H/'remote_bootstrap.py').read_text().split('\ntry:\n',1)[0]
body=r'''
LOG=ROOT/'probe-driver.log';STATE=ROOT/'probe-state.json';PROBES=ROOT/'probes';PROBES.mkdir(exist_ok=True)
start=time.monotonic()
while True:
 state=json.loads((ROOT/'bootstrap-state.json').read_text())
 if state['phase']=='READY_FOR_OMEGA_PROBE':break
 if state['phase']=='FAILED':raise RuntimeError('Bootstrap failed; see retained log')
 if time.monotonic()-start>14400:raise RuntimeError('Bootstrap wait expired')
 time.sleep(15)
env['PATH']=str(ROOT/'tools/curl-8.23.0_9-win64-mingw/bin')+';'+str(TOOL/'bin')+';'+str(GIT.parent)+';'+env.get('PATH','')
lake=TOOL/'bin/lake.exe';lean=TOOL/'bin/lean.exe'
query='import os,json;print(json.dumps({k:os.environ[k] for k in ["LEAN_PATH","LEAN_SYSROOT"] if k in os.environ}))'
extra=json.loads(subprocess.check_output([str(lake),'env',str(Path(os.sys.executable)),'-c',query],cwd=WS,env=env,text=True,timeout=120))
env.update(extra);env['LEAN_PATH']=str(PROBES)+';'+env.get('LEAN_PATH','')
results=[]
def probe(name):
 global LOG
 LOG=ROOT/(name+'-compile.log');path=PROBES/(name+'.lean');stamp=time.monotonic();record={'name':name,'source_sha256':hashlib.sha256(path.read_bytes()).hexdigest()}
 try:
  run([lean,'-j1','-M8192','-o',PROBES/(name+'.olean'),path],'compile_'+name,cwd=PROBES,timeout=600);record['pass']=True
 except Exception as ex:record.update({'pass':False,'error':repr(ex)})
 record['seconds']=time.monotonic()-stamp;record['log']=LOG.read_text(encoding='utf-8',errors='replace');results.append(record)
 (ROOT/'probe-results.json').write_text(json.dumps(results,indent=2)+'\n');print(json.dumps(record),flush=True)
probe('_OmegaProbe')
LOG=ROOT/'bridge-dependencies.log'
roots=json.loads((ROOT/'bridge-cache-roots.json').read_text())
run([lake,'exe','cache','get',*roots],'bridge_targeted_cache',cwd=WS,timeout=3600)
run([lake,'build','+PA196.Arithmetic.Machine.Exact.PAStepSemantics:olean','+PA196.Arithmetic.Machine.Exact.PAHaltingFormula:olean'],'bridge_dependencies',cwd=WS,timeout=10800)
for name in ['DefinitionsProposal','LiteralStandardStep'] :probe(name)
if next(r['pass'] for r in results if r['name']=='LiteralStandardStep'):probe('LiteralFiniteTrace')
if next(r['pass'] for r in results if r['name']=='DefinitionsProposal'):probe('GenericStep')
note('FIRST_PROBE_BATCH_COMPLETE',results=[{'name':r['name'],'pass':r['pass'],'seconds':r['seconds']} for r in results])
'''
(H/'remote_probes.py').write_text(common+body)
files={'remote_probes.py':(H/'remote_probes.py').read_bytes(),'bridge-cache-roots.json':json.dumps(json.loads((H/'bridge-readiness.json').read_text())['external']).encode()}
for name,lane in [('_OmegaProbe','bb196-lean-weak-theory'),('DefinitionsProposal','bb196-lean-bb-bridge'),('LiteralStandardStep','bb196-lean-bb-bridge'),('LiteralFiniteTrace','bb196-lean-bb-bridge')]:files['probes/'+name+'.lean']=(root/'lanes'/lane/(name+'.lean')).read_bytes()
files['probes/GenericStep.lean']=(root/'lanes/integration/bb196-lean/GenericStep.lean').read_bytes()
ps=['$ErrorActionPreference="Stop"','New-Item -ItemType Directory -Force -Path "C:/K215Proof/BB196/probes" | Out-Null']
for n,data in files.items():
 ps.append('[IO.File]::WriteAllBytes("C:/K215Proof/BB196/'+n+'",[Convert]::FromBase64String("'+base64.b64encode(data).decode()+'"))')
 ps.append('if((Get-FileHash -LiteralPath "C:/K215Proof/BB196/'+n+'" -Algorithm SHA256).Hash.ToLower() -ne "'+hashlib.sha256(data).hexdigest()+'"){throw "Transfer hash mismatch"}')
ps+=['& C:/K215Proof/tools/python314/python.exe C:/K215Proof/BB196/remote_probes.py','if($LASTEXITCODE -ne 0){throw "probe driver failed; inspect retained log"}']
payload={'DocumentName':'AWS-RunPowerShellScript','InstanceIds':['i-0d554310f02f6be10'],'Comment':'BB196 bounded five source probes after bootstrap; exact hashes','Parameters':{'commands':ps,'executionTimeout':['28800']},'TimeoutSeconds':180}
p=H/'ssm-probes-v3.json';p.write_text(json.dumps(payload,indent=2)+'\n');print(p.stat().st_size,hashlib.sha256(p.read_bytes()).hexdigest())
