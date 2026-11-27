from pathlib import Path
import json,hashlib,subprocess,re,base64,zlib,datetime
R=Path(r'C:\Users\glaze\Documents\Codex\2026-11-12\k215-optimization'); B=R/'lanes/champion-lean-build'; P=B/'project'
sha=lambda b:hashlib.sha256(b).hexdigest()
raw=Path(r'C:\Users\glaze\Downloads\champion-lemmas29-evidence.json').read_bytes();assert sha(raw)=='e75d385417e6d3c3e67fa390aa0c8cb42ff4ad8a53f16f1577df6ebe5dc3709c'
rs=json.loads(raw)['results']
import ast
old_data=next(ast.literal_eval(n.value) for n in ast.parse((B/'remote_next_lemmas29.py').read_text()).body if isinstance(n,ast.Assign) and any(isinstance(a,ast.Name) and a.id=='DATA' for a in n.targets))
for rec in rs:assert sha(base64.b64decode(old_data[rec['name']]))==rec['sha256']
(P/'ExpansionSubstitutionAudit.lean').write_bytes(base64.b64decode(old_data['ExpansionSubstitutionAudit.lean']))
(B/'next-lemmas29-complete.json').write_bytes(raw);(B/'next-lemmas29-results.json').write_text(json.dumps(rs,indent=2)+'\n');(B/'next-lemmas29-handle.txt').write_text('4d5582d9-ca11-4174-89c1-0c29701ce99e\n')
pairs=[('lanes/k214-lean/Semantic/NumericSeed.lean','Champion/K214/Semantic/NumericSeed.lean','04086d23409d40871c9472ebe438c812e90ce09bd1c51008335402dbb92268d1'),('lanes/efa-lean/Proof/SubtractionDiagonal.lean','Champion/EFA303/Proof/SubtractionDiagonal.lean','4d4602589dd7615856e25ba3e0790f27e568bdb0a5921923de9c66cb1b2166f6'),('lanes/pra-lean/Proof/ExpansionSubstitution.lean','Champion/PRA243/Proof/ExpansionSubstitution.lean','5050c27801af6efe89ec6e848c3e6ca4d52f8688aaa9b0864f7c68b41049cc7a')]
for source,dest,pin in pairs:
 raw=(R/source).read_bytes();assert sha(raw)==pin;(P/dest).write_bytes(raw)
audits={'NumericSeedAudit.lean':('Champion.K214.Semantic.NumericSeed',['K214.Numeric.sat_negativeCore','K214.Numeric.sat_gate_iff_seed','K214.Numeric.sat_gate_distinct_iff','K214.Numeric.sat_gate_repeated']),'SubtractionDiagonalAudit.lean':('Champion.EFA303.Proof.SubtractionDiagonal',['EFA303.Proof.SubtractionDiagonal.previousValue','EFA303.Proof.SubtractionDiagonal.subtractionOnFirst','EFA303.Proof.SubtractionDiagonal.subtractionDiagonal'])}
for file,(module,exports) in audits.items():
 (P/file).write_text('module\npublic import '+module+'\n'+''.join('#check @'+x+'\n#print axioms '+x+'\n' for x in exports),encoding='utf-8',newline='\n')
subprocess.run([str(Path(r'C:\Users\glaze\AppData\Local\Python\bin\python.exe')),'-B','-X','utf8',str(B/'generate_q218_coverage_chunk.py'),'--source',str(R/'lanes/q-machine/viable-alternative/q-full218/source.sites.json'),'--accepted-dir',str(P/'Q218'),'--out-dir',str(P/'Q218/Coverage64'),'--start','8','--count','6'],check=True,timeout=15)
names=[x[1] for x in pairs]+list(audits)+['ExpansionSubstitutionAudit.lean','Q218/Coverage64/Chunk0008_0014.lean','Q218/Coverage64/Chunk0008_0014Audit.lean']
DATA={n:base64.b64encode((P/n).read_bytes()).decode() for n in names};HASHES={n:sha((P/n).read_bytes())for n in names}
t=(B/'remote_next_lemmas29.py').read_text()
t=re.sub(r'^DATA=.*$',lambda m:'DATA='+repr(DATA),t,flags=re.M);t=re.sub(r'^HASHES=.*$',lambda m:'HASHES='+repr(HASHES),t,flags=re.M)
t=t.replace("OUT=Path('C:/K215Proof/Champions20261113/next-lemmas29')","OUT=Path('C:/K215Proof/Champions20261113/next-lemmas30')")
adds=[('Champion/K214/Semantic/NumericDecode',28,'9dfc132e116f1d7223e43c30ab9bc5b8385f1ea154943ce13c7124adce95bc17'),('Champion/EFA303/Proof/ZeroTestAddition',29,'8ca4fde7ea8b0f40c87be0c9caad09d99429434cedbc96ea3a1d87083c5bc69b')]
t=t.replace('cache_sources=[','cache_sources=[\n'+''.join(f" ({stem!r},Path('C:/K215Proof/Champions20261113/next-lemmas{batch}'),{pin!r}),\n" for stem,batch,pin in adds))
compile(t,'remote_next_lemmas30.py','exec');(B/'remote_next_lemmas30.py').write_text(t,encoding='utf-8',newline='\n');(B/'next-lemmas30-inputs.json').write_text(json.dumps(HASHES,indent=2)+'\n')
packed=zlib.compress(t.encode(),9);payload=base64.b64encode(packed).decode();out='C:/K215Proof/Champions20261113/next-lemmas30'
commands=["$ErrorActionPreference = 'Stop'",f"New-Item -ItemType Directory -Force -Path '{out}' | Out-Null",f"[IO.File]::WriteAllBytes('{out}/payload.zlib', [Convert]::FromBase64String('{payload}'))",f"if ((Get-FileHash -LiteralPath '{out}/payload.zlib' -Algorithm SHA256).Hash.ToLowerInvariant() -ne '{sha(packed)}') {{ throw 'Payload hash mismatch' }}",f"[IO.File]::WriteAllText('{out}/launcher.py', 'from pathlib import Path; import zlib; exec(zlib.decompress(Path(\"{out}/payload.zlib\").read_bytes()))')",f"& 'C:/K215Proof/tools/python314/python.exe' '{out}/launcher.py'","if ($LASTEXITCODE -ne 0) { throw 'Lean checks failed; evidence retained' }"]
req={'InstanceIds':['i-0d554310f02f6be10'],'DocumentName':'AWS-RunPowerShellScript','Comment':'K numeric seed, EFA diagonal, PRA substitution repair, Q coverage','Parameters':{'commands':commands}}
assert len(req['Comment'])<=100
raw=json.dumps(req,indent=2).encode();(B/'next-lemmas30-ssm.json').write_bytes(raw)
print('REQUEST30',len(raw),sha(raw));print('INPUTS30',json.dumps(HASHES))