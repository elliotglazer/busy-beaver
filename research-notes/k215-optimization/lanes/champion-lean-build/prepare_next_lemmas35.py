from pathlib import Path
import json,hashlib,re,base64,zlib
R=Path(r'C:\Users\glaze\Documents\Codex\2026-11-12\k215-optimization');B=R/'lanes/champion-lean-build';P=B/'project';sha=lambda b:hashlib.sha256(b).hexdigest()
src=R/'lanes/pra-lean/Proof/ClosedSourceIndices.lean';pin='97e0cae0c75beed7de50ea64291a1917fd5a3286ca1779053d9c8c11a72e393e';assert sha(src.read_bytes())==pin
name='Champion/PRA243/Proof/ClosedSourceIndices.lean';(P/name).write_bytes(src.read_bytes());exports=json.loads((R/'lanes/pra-lean/closed-source-indices-module.json').read_text())['audit_exports']
audit='ClosedSourceIndicesAudit.lean';(P/audit).write_text('module\npublic import Champion.PRA243.Proof.ClosedSourceIndices\n'+''.join('#check @'+x+'\n#print axioms '+x+'\n' for x in exports),encoding='utf-8',newline='\n')
DATA={n:base64.b64encode((P/n).read_bytes()).decode() for n in [name,audit]};HASHES={n:sha((P/n).read_bytes()) for n in DATA}
t=(B/'remote_next_lemmas33.py').read_text()
for key,value in [('DATA',DATA),('HASHES',HASHES)]:t=re.sub(r'^'+key+r'=.*$',lambda m:key+'='+repr(value),t,flags=re.M)
t=t.replace("OUT=Path('C:/K215Proof/Champions20261113/next-lemmas33')","OUT=Path('C:/K215Proof/Champions20261113/next-lemmas35')")
accepted=json.loads((B/'next-lemmas33-results.json').read_text());assert any(x['name']=='Champion/PRA243/Proof/ClosedGrounding.lean' and x['pass'] and x['sha256']=='504d2ef43f88292c89fdb35b2bab0553e33d299760e626e2a0a51973151ec0b3' for x in accepted)
t=t.replace('cache_sources=[',"cache_sources=[\n ('Champion/PRA243/Proof/ClosedGrounding',Path('C:/K215Proof/Champions20261113/next-lemmas33'),'504d2ef43f88292c89fdb35b2bab0553e33d299760e626e2a0a51973151ec0b3'),\n")
snapshot='''qout=Path('C:/K215Proof/Champions20261113/next-lemmas34')
qj=qout/'q218-queue0046_0430-results.jsonl'
qrows=[json.loads(x) for x in qj.read_text().splitlines() if x] if qj.exists() else []
qstate={'utc':time.strftime('%Y-%m-%dT%H:%M:%SZ',time.gmtime()),'leaf_results':json.loads((qout/'results.json').read_text()) if (qout/'results.json').exists() else [],'completed_chunks':sum(bool(r['pass']) for r in qrows),'last_chunk':qrows[-1] if qrows else None,'complete_file_exists':(qout/'q218-queue0046_0430-complete.json').exists()}
'''
t=t.replace('import zlib\nbundle=',snapshot+'\nimport zlib\nbundle=');t=t.replace("bundle=json.dumps({'results':results}).encode()","bundle=json.dumps({'results':results,'queue34_snapshot':qstate}).encode()")
compile(t,'remote_next_lemmas35.py','exec');(B/'remote_next_lemmas35.py').write_text(t,encoding='utf-8',newline='\n');(B/'next-lemmas35-inputs.json').write_text(json.dumps(HASHES,indent=2)+'\n')
packed=zlib.compress(t.encode(),9);payload=base64.b64encode(packed).decode();out='C:/K215Proof/Champions20261113/next-lemmas35'
req=json.loads((B/'next-lemmas33-ssm.json').read_text());req['Comment']='PRA grounding at original source indices, plus read-only Q queue progress';commands=[c.replace('next-lemmas33','next-lemmas35') for c in req['Parameters']['commands']];commands[2]=f"[IO.File]::WriteAllBytes('{out}/payload.zlib', [Convert]::FromBase64String('{payload}'))";commands[3]=f"if ((Get-FileHash -LiteralPath '{out}/payload.zlib' -Algorithm SHA256).Hash.ToLowerInvariant() -ne '{sha(packed)}') {{ throw 'Payload hash mismatch' }}";req['Parameters']['commands']=commands
raw=json.dumps(req,indent=2).encode();(B/'next-lemmas35-ssm.json').write_bytes(raw);print('REQUEST35',len(raw),sha(raw))
