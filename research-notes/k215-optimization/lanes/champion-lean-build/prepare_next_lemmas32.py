from pathlib import Path
import json,hashlib,re,base64,zlib
R=Path(r'C:\Users\glaze\Documents\Codex\2026-11-12\k215-optimization');B=R/'lanes/champion-lean-build';P=B/'project';sha=lambda b:hashlib.sha256(b).hexdigest()
raw=Path(r'C:\Users\glaze\Downloads\champion-lemmas31-evidence.json').read_bytes();assert sha(raw)=='bc4876cc1d101f7d4555edd2baaad1f4c6a7e51c2fd3b7fdb455481c4ea54773';rs=json.loads(raw)['results'];assert all(x['pass'] for x in rs)
(B/'next-lemmas31-complete.json').write_bytes(raw);(B/'next-lemmas31-results.json').write_text(json.dumps(rs,indent=2)+'\n');(B/'next-lemmas31-handle.txt').write_text('87bab9ae-2e04-419c-b227-231382f308a3\n')
source=R/'lanes/efa-lean/Proof/InductionBase.lean';assert sha(source.read_bytes())=='a89d8fa3ea7eec4d22c6607854bfcb7d07acd2c10d2659651ae1f803fafd64ec';name='Champion/EFA303/Proof/InductionBase.lean';(P/name).write_bytes(source.read_bytes())
exports=['negStable','conditionBase','defectBase','conditionStep','defectStepBeforeBoolean'];audit='module\npublic import Champion.EFA303.Proof.InductionBase\n'+''.join('#check @EFA303.Proof.InductionBase.'+x+'\n#print axioms EFA303.Proof.InductionBase.'+x+'\n'for x in exports);(P/'InductionBaseAudit.lean').write_text(audit,encoding='utf-8',newline='\n')
names=[name,'InductionBaseAudit.lean'];DATA={n:base64.b64encode((P/n).read_bytes()).decode()for n in names};HASHES={n:sha((P/n).read_bytes())for n in names}
assets=[('generate_q218_coverage_chunk.py',B/'generate_q218_coverage_chunk.py','0913ccb3e292687d32d6cc2fec4ac48592360b3b176b5c5e94cbaa805ab8f7a1'),('q218_coverage_pilot.py',R/'lanes/q-machine/viable-alternative/q218_coverage_pilot.py','abff0996c176efd1dbea12bed2053127381b08481ef4cf9d68e62cc41d020227'),('q218-source.sites.json',R/'lanes/q-machine/viable-alternative/q-full218/source.sites.json','70cfd2c7fb18e49ac47d0e2ce9b578f4d3ef69943a8bad1efd72d167cea5ddfd')]
ASSETS={};APH={}
for n,p,pin in assets:
 raw=p.read_bytes();assert sha(raw)==pin;ASSETS[n]=base64.b64encode(raw).decode();APH[n]=pin
assets_code='ASSETS='+repr(ASSETS)+'\nASSET_HASHES='+repr(APH)+'''\nfor name,data in ASSETS.items():
 raw=base64.b64decode(data);assert hashlib.sha256(raw).hexdigest()==ASSET_HASHES[name]
 p=OUT/name
 if p.exists():assert p.read_bytes()==raw
 else:p.write_bytes(raw)
'''
t=(B/'remote_next_lemmas31.py').read_text();t=re.sub(r'^DATA=.*$',lambda m:'DATA='+repr(DATA),t,flags=re.M);t=re.sub(r'^HASHES=.*$',lambda m:'HASHES='+repr(HASHES),t,flags=re.M);t=t.replace("OUT=Path('C:/K215Proof/Champions20261113/next-lemmas31')","OUT=Path('C:/K215Proof/Champions20261113/next-lemmas32')")
t=t.replace('# A module search root',assets_code+'\n# A module search root')
t=t.replace('cache_sources=[',"cache_sources=[\n ('Champion/EFA303/Proof/SubtractionDiagonal',Path('C:/K215Proof/Champions20261113/next-lemmas30'),'4d4602589dd7615856e25ba3e0790f27e568bdb0a5921923de9c66cb1b2166f6'),\n")
pilot_code='''import contextlib,importlib.util
pilot_spec=importlib.util.spec_from_file_location('q218_coverage_pilot',OUT/'q218_coverage_pilot.py')
pilot=importlib.util.module_from_spec(pilot_spec);pilot_spec.loader.exec_module(pilot)
def run_step(args,phase,cwd,timeout,log):
 global LOG
 LOG=log
 run(args,phase,cwd=cwd,timeout=timeout)
pilot_ok=False;pilot_error=None
try:
 with (OUT/'pilot-driver.log').open('w',encoding='utf-8') as pf, contextlib.redirect_stdout(pf):
  pilot.run_pilot(generator=OUT/'generate_q218_coverage_chunk.py',source=OUT/'q218-source.sites.json',out=OUT,lean=TOOL/'bin/lean.exe',run_step=run_step)
 pilot_ok=True
except Exception as ex:pilot_error=repr(ex)
pilot_journal=OUT/'q218-pilot14_46-results.jsonl'
pilot_rows=[json.loads(line) for line in pilot_journal.read_text().splitlines() if line] if pilot_journal.exists() else []
pilot_info={'pass':pilot_ok,'error':pilot_error,'chunks':pilot_rows,'diagnostics':{}}
if not pilot_ok:
 for p in sorted(OUT.rglob('*.log')):
  if p.stat().st_size:pilot_info['diagnostics'][str(p.relative_to(OUT))]=p.read_text(encoding='utf-8',errors='replace')[-5000:]
print('PILOT_SUMMARY='+json.dumps({'pass':pilot_ok,'error':pilot_error,'completed_chunks':sum(bool(x['pass']) for x in pilot_rows)}),flush=True)
'''
t=t.replace('import zlib\nbundle=',pilot_code+'\nimport zlib\nbundle=');t=t.replace("bundle=json.dumps({'results':results}).encode()","bundle=json.dumps({'results':results,'pilot':pilot_info}).encode()");t=t.replace("assert all(x['pass'] for x in results),'One or more Lean checks failed; inspect results.json'","assert all(x['pass'] for x in results) and pilot_ok,'One or more Lean checks failed; inspect results and pilot logs'")
compile(t,'remote_next_lemmas32.py','exec');(B/'remote_next_lemmas32.py').write_text(t,encoding='utf-8',newline='\n');(B/'next-lemmas32-inputs.json').write_text(json.dumps({'lean':HASHES,'assets':APH},indent=2)+'\n')
packed=zlib.compress(t.encode(),9);payload=base64.b64encode(packed).decode();out='C:/K215Proof/Champions20261113/next-lemmas32'
req=json.loads((B/'next-lemmas31-ssm.json').read_text());req['Comment']='EFA induction base and bounded serial Q218 coverage pilot';commands=[c.replace('next-lemmas31','next-lemmas32')for c in req['Parameters']['commands']];commands[2]=f"[IO.File]::WriteAllBytes('{out}/payload.zlib', [Convert]::FromBase64String('{payload}'))";commands[3]=f"if ((Get-FileHash -LiteralPath '{out}/payload.zlib' -Algorithm SHA256).Hash.ToLowerInvariant() -ne '{sha(packed)}') {{ throw 'Payload hash mismatch' }}";req['Parameters']['commands']=commands
raw=json.dumps(req,indent=2).encode();assert len(raw)<64000;(B/'next-lemmas32-ssm.json').write_bytes(raw);print('REQUEST32',len(raw),sha(raw))