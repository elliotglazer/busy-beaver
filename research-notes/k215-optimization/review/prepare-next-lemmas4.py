from pathlib import Path
import json,ast,base64,hashlib,zlib,datetime
R=Path(r'C:/Users/glaze/Documents/Codex/2026-11-12/k215-optimization');B=R/'lanes/champion-lean-build';sha=lambda b:hashlib.sha256(b).hexdigest()
blob=Path(r'C:/Users/glaze/Downloads/champion-lemmas1-3-evidence.json').read_bytes();bundle=json.loads(blob)
(B/'lemmas1-3-evidence.json').write_bytes(blob)
for n,inv in bundle.items():
 key=n.replace('champion-','').replace('-invocation.json','');rows=[json.loads(x[len('CHECK_RESULT='):]) for x in inv['StandardOutputContent'].splitlines() if x.startswith('CHECK_RESULT=')]
 (B/(key+'-results.json')).write_text(json.dumps(rows,indent=2)+'\n');(B/(key+'-invocation.json')).write_text(json.dumps(inv,indent=2)+'\n')
 print(key,inv['Status'],[(x['name'],x['pass']) for x in rows])
old=(B/'project/Champion/PRA243/Proof/FiniteExpansion.lean').read_bytes();new=(R/'lanes/pra-lean/Proof/FiniteExpansion.lean').read_bytes()
assert sha(new)=='e8b9912edb4b158a78b6490553c2b7d1ab8f5201c7c375324c395c95b843826d';assert new==old.replace(b'induction left generalizing right with',b'induction left with')
(B/'project/Champion/PRA243/Proof/FiniteExpansion.lean').write_bytes(new)
s=(B/'remote_next_lemmas3.py').read_text();tree=ast.parse(s);data={};hashes={}
for n in tree.body:
 if isinstance(n,ast.Assign) and getattr(n.targets[0],'id',None)=='DATA':previous=ast.literal_eval(n.value)
name='Champion/PRA243/Proof/FiniteExpansion.lean';data[name]=base64.b64encode(new).decode();hashes[name]=sha(new)
data['PRAExpansionAudit.lean']=previous['PRAExpansionAudit.lean'];hashes['PRAExpansionAudit.lean']=sha(base64.b64decode(data['PRAExpansionAudit.lean']))
lines=s.splitlines(keepends=True)
for n in sorted(tree.body,key=lambda n:n.lineno,reverse=True):
 if isinstance(n,ast.Assign) and getattr(n.targets[0],'id',None) in ('DATA','HASHES'):
  key=n.targets[0].id;lines[n.lineno-1:n.end_lineno]=[key+'='+repr(data if key=='DATA' else hashes)+'\n']
s=''.join(lines).replace("OUT=Path('C:/K215Proof/Champions20261113/next-lemmas3')","OUT=Path('C:/K215Proof/Champions20261113/next-lemmas4')")
(B/'remote_next_lemmas4.py').write_text(s);payload=zlib.compress(s.encode(),9);remote='C:/K215Proof/Champions20261113/next-lemmas4'
launch=f'from pathlib import Path; import zlib; exec(zlib.decompress(Path("{remote}/payload.zlib").read_bytes()))'
commands=["$ErrorActionPreference = 'Stop'",f"New-Item -ItemType Directory -Force -Path '{remote}' | Out-Null",f"[IO.File]::WriteAllBytes('{remote}/payload.zlib', [Convert]::FromBase64String('{base64.b64encode(payload).decode()}'))",f"if ((Get-FileHash -LiteralPath '{remote}/payload.zlib' -Algorithm SHA256).Hash.ToLowerInvariant() -ne '{sha(payload)}') {{ throw 'Payload hash mismatch' }}",f"[IO.File]::WriteAllText('{remote}/launcher.py', '{launch}')",f"& 'C:/K215Proof/tools/python314/python.exe' '{remote}/launcher.py'","if ($LASTEXITCODE -ne 0) { throw 'Lean checks failed; evidence retained' }"]
x={'InstanceIds':['i-0d554310f02f6be10'],'DocumentName':'AWS-RunPowerShellScript','Comment':'PRA finite expansion minimal induction syntax repair and axiom audit','Parameters':{'commands':commands,'executionTimeout':['900']}}
(B/'next-lemmas4-ssm.json').write_text(json.dumps(x));(B/'next-lemmas4-inputs.json').write_text(json.dumps(hashes,indent=2)+'\n')
print('PRA repair payload bytes', (B/'next-lemmas4-ssm.json').stat().st_size)
