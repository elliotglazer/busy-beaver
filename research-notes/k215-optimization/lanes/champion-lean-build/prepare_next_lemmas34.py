from pathlib import Path
import json,hashlib,re,base64,zlib
R=Path(r'C:\Users\glaze\Documents\Codex\2026-11-12\k215-optimization');B=R/'lanes/champion-lean-build';P=B/'project';sha=lambda b:hashlib.sha256(b).hexdigest()
raw=Path(r'C:\Users\glaze\Downloads\champion-lemmas33-evidence.json').read_bytes();assert sha(raw)=='8f0845ff26d9b4ad580e5202cf5846ec4c486cee7365db0194d5bd54af15c65e';rs=json.loads(raw)['results'];pins=json.loads((B/'next-lemmas33-inputs.json').read_text());assert all(pins[x['name']]==x['sha256'] for x in rs)
(B/'next-lemmas33-complete.json').write_bytes(raw);(B/'next-lemmas33-results.json').write_text(json.dumps(rs,indent=2)+'\n');(B/'next-lemmas33-handle.txt').write_text('a3c15a80-8b4b-49c9-a2e7-d62172a6a4b0\n')
pairs=[('lanes/k214-lean/Semantic/NumericEmitter.lean','Champion/K214/Semantic/NumericEmitter.lean','b4ab08c5a61a57f05676b676565456df465e939cc7e9d6514a83f5086fddb363'),('lanes/efa-lean/Proof/InductionBoolean.lean','Champion/EFA303/Proof/InductionBoolean.lean','4f51bfa510de9b9014210a26f9c157bff4dac64a4d2cfc354d8398a4f7150e62')]
for source,dest,pin in pairs:
 raw=(R/source).read_bytes();assert sha(raw)==pin;(P/dest).write_bytes(raw)
exports=json.loads((R/'lanes/efa-lean/InductionBoolean-build-request.json').read_text())['exports']
(P/'InductionBooleanAudit.lean').write_text('module\npublic import Champion.EFA303.Proof.InductionBoolean\n'+''.join('#check @'+x+'\n#print axioms '+x+'\n' for x in exports),encoding='utf-8',newline='\n')
names=[x[1] for x in pairs]+['NumericEmitterAudit.lean','InductionBooleanAudit.lean'];DATA={n:base64.b64encode((P/n).read_bytes()).decode() for n in names};HASHES={n:sha((P/n).read_bytes()) for n in names}
assets=[('generate_q218_coverage_chunk.py',B/'generate_q218_coverage_chunk.py','0913ccb3e292687d32d6cc2fec4ac48592360b3b176b5c5e94cbaa805ab8f7a1'),('q218_coverage_queue.py',R/'lanes/q-machine/viable-alternative/q218_coverage_queue.py','d3ba69d246cf25b53974bedf9c5f90b1ff592c1f66dbaeedf3ab1ac717b027dd'),('q218-source.sites.json',R/'lanes/q-machine/viable-alternative/q-full218/source.sites.json','70cfd2c7fb18e49ac47d0e2ce9b578f4d3ef69943a8bad1efd72d167cea5ddfd')]
ASSETS={};APH={}
for n,p,pin in assets:
 raw=p.read_bytes();assert sha(raw)==pin;ASSETS[n]=base64.b64encode(raw).decode();APH[n]=pin
t=(B/'remote_next_lemmas32.py').read_text()
for key,value in [('DATA',DATA),('HASHES',HASHES),('ASSETS',ASSETS),('ASSET_HASHES',APH)]: t=re.sub(r'^'+key+r'=.*$',lambda m:key+'='+repr(value),t,flags=re.M)
t=t.replace("OUT=Path('C:/K215Proof/Champions20261113/next-lemmas32')","OUT=Path('C:/K215Proof/Champions20261113/next-lemmas34')")
cache=[('Champion/K214/Semantic/NumericSeed',31,'ede82198a0fc5d0c51d555705de06860bdc4bb26e1ec431dfe689740b1c3be43'),('Champion/EFA303/Proof/InductionBase',32,'a89d8fa3ea7eec4d22c6607854bfcb7d07acd2c10d2659651ae1f803fafd64ec')]
for stem,batch,pin in cache:
 accepted=json.loads((B/f'next-lemmas{batch}-results.json').read_text());assert any(x['name']==stem+'.lean' and x['sha256']==pin and x['pass'] for x in accepted)
t=t.replace('cache_sources=[','cache_sources=[\n'+''.join(f" ({stem!r},Path('C:/K215Proof/Champions20261113/next-lemmas{batch}'),{pin!r}),\n" for stem,batch,pin in cache))
t=t.replace('q218_coverage_pilot','q218_coverage_queue').replace('pilot.run_pilot(','pilot.run_queue(').replace('run_step=run_step)','run_step=run_step,start=46,stop=430,max_sites=6)').replace('q218-pilot14_46-results.jsonl','q218-queue0046_0430-results.jsonl')
compact='''full_bundle=json.dumps({'results':results,'queue':pilot_info}).encode()
(OUT/'full-results.json').write_bytes(full_bundle)
compact_rows=[]
for r in pilot_rows:
 c={k:r[k] for k in ['start','stop','branches','pass','seconds','finished_utc','manifest_sha256'] if k in r}
 c['full_record_sha256']=hashlib.sha256(json.dumps(r,sort_keys=True,separators=(',',':')).encode()).hexdigest()
 c['checks']=[{k:v for k,v in a.items() if k in ['name','sha256','pass','error']} for a in r.get('checks',[])]
 c['axiom_counts']={}
 for v in r.get('axioms',{}).values():
  key=','.join(v);c['axiom_counts'][key]=c['axiom_counts'].get(key,0)+1
 if 'error' in r:c['error']=r['error']
 compact_rows.append(c)
laststem=f"Chunk{pilot_rows[-1]['start']:04d}_{pilot_rows[-1]['stop']:04d}" if pilot_rows else ''
diag={k:v for k,v in pilot_info['diagnostics'].items() if laststem and laststem in k}
compact_info={'pass':pilot_ok,'error':pilot_error,'chunks':compact_rows,'diagnostics':diag,'full_bundle_path':str(OUT/'full-results.json'),'full_bundle_sha256':hashlib.sha256(full_bundle).hexdigest(),'full_bundle_bytes':len(full_bundle),'queue_plan_sha256':'f28f5346638f9c844d4d1dd60e97e842be22604bb5675167e051de11b820e33b'}
'''
t=t.replace('import zlib\nbundle=',compact+'\nimport zlib\nbundle=')
t=t.replace("bundle=json.dumps({'results':results,'pilot':pilot_info}).encode()","bundle=json.dumps({'results':results,'queue':compact_info}).encode()")
compile(t,'remote_next_lemmas34.py','exec');(B/'remote_next_lemmas34.py').write_text(t,encoding='utf-8',newline='\n');(B/'next-lemmas34-inputs.json').write_text(json.dumps({'lean':HASHES,'assets':APH,'queue':[46,430,6],'queue_plan_sha256':'f28f5346638f9c844d4d1dd60e97e842be22604bb5675167e051de11b820e33b'},indent=2)+'\n')
packed=zlib.compress(t.encode(),9);payload=base64.b64encode(packed).decode();out='C:/K215Proof/Champions20261113/next-lemmas34'
req=json.loads((B/'next-lemmas33-ssm.json').read_text());req['Comment']='K emitter repair; EFA Boolean induction; 64 sequential checked Q218 chunks';commands=[c.replace('next-lemmas33','next-lemmas34') for c in req['Parameters']['commands']];commands[2]=f"[IO.File]::WriteAllBytes('{out}/payload.zlib', [Convert]::FromBase64String('{payload}'))";commands[3]=f"if ((Get-FileHash -LiteralPath '{out}/payload.zlib' -Algorithm SHA256).Hash.ToLowerInvariant() -ne '{sha(packed)}') {{ throw 'Payload hash mismatch' }}";req['Parameters']['commands']=commands
raw=json.dumps(req,indent=2).encode();assert len(raw)<64000;(B/'next-lemmas34-ssm.json').write_bytes(raw);print('REQUEST34',len(raw),sha(raw))
