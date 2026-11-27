from pathlib import Path
import json,ast,base64,hashlib,zlib,datetime
R=Path(r'C:/Users/glaze/Documents/Codex/2026-11-12/k215-optimization');B=R/'lanes/champion-lean-build';sha=lambda b:hashlib.sha256(b).hexdigest()
blob=Path(r'C:/Users/glaze/Downloads/champion-next-lemmas4-invocation.json').read_bytes();inv=json.loads(blob);assert inv['Status']=='Success';(B/'next-lemmas4-invocation.json').write_bytes(blob)
rows=[json.loads(x[len('CHECK_RESULT='):]) for x in inv['StandardOutputContent'].splitlines() if x.startswith('CHECK_RESULT=')];assert len(rows)==4 and all(r['pass'] for r in rows);(B/'next-lemmas4-results.json').write_text(json.dumps(rows,indent=2)+'\n')
name='Champion/EFA303/Proof/BareIdentity.lean';raw=(R/'lanes/efa-lean/Proof/BareIdentity.lean').read_bytes();assert sha(raw)=='10d6522b550f45a315d5efe172ce822007a65afd2712a002de66a8a26703d7a6';dst=B/'project'/name;dst.parent.mkdir(exist_ok=True,parents=True);dst.write_bytes(raw)
data={name:base64.b64encode(raw).decode()};hashes={name:sha(raw)}
audit='module\npublic import Champion.EFA303.Proof.BareIdentity\n#check EFA303.Proof.BareIdentity.identityEq\n#print axioms EFA303.Proof.BareIdentity.identityEq\n';data['BareIdentityAudit.lean']=base64.b64encode(audit.encode()).decode();hashes['BareIdentityAudit.lean']=sha(audit.encode())
s=(B/'remote_next_lemmas4.py').read_text();lines=s.splitlines(keepends=True)
for n in sorted(ast.parse(s).body,key=lambda n:n.lineno,reverse=True):
 if isinstance(n,ast.Assign) and getattr(n.targets[0],'id',None) in ('DATA','HASHES'):
  key=n.targets[0].id;lines[n.lineno-1:n.end_lineno]=[key+'='+repr(data if key=='DATA' else hashes)+'\n']
s=''.join(lines).replace("OUT=Path('C:/K215Proof/Champions20261113/next-lemmas4')","OUT=Path('C:/K215Proof/Champions20261113/next-lemmas5')")
s=s.replace('cache_sources=[',"cache_sources=[\n ('Champion/EFA303/Proof/HornErasure',Path('C:/K215Proof/Champions20261113/next-lemmas3'),'95d47e04b36f28344d04a0b2ece71063e5d8670fe6a2028a464872664729e7f6'),")
(B/'remote_next_lemmas5.py').write_text(s);payload=zlib.compress(s.encode(),9);remote='C:/K215Proof/Champions20261113/next-lemmas5'
launch=f'from pathlib import Path; import zlib; exec(zlib.decompress(Path("{remote}/payload.zlib").read_bytes()))'
commands=["$ErrorActionPreference = 'Stop'",f"New-Item -ItemType Directory -Force -Path '{remote}' | Out-Null",f"[IO.File]::WriteAllBytes('{remote}/payload.zlib', [Convert]::FromBase64String('{base64.b64encode(payload).decode()}'))",f"if ((Get-FileHash -LiteralPath '{remote}/payload.zlib' -Algorithm SHA256).Hash.ToLowerInvariant() -ne '{sha(payload)}') {{ throw 'Payload hash mismatch' }}",f"[IO.File]::WriteAllText('{remote}/launcher.py', '{launch}')",f"& 'C:/K215Proof/tools/python314/python.exe' '{remote}/launcher.py'","if ($LASTEXITCODE -ne 0) { throw 'Lean checks failed; evidence retained' }"]
x={'InstanceIds':['i-0d554310f02f6be10'],'DocumentName':'AWS-RunPowerShellScript','Comment':'EFA bare identity from retained axioms and exact axiom audit','Parameters':{'commands':commands,'executionTimeout':['900']}}
(B/'next-lemmas5-ssm.json').write_text(json.dumps(x));(B/'next-lemmas5-inputs.json').write_text(json.dumps(hashes,indent=2)+'\n')
print(json.dumps({'batch4_pass':True,'batch5_inputs':hashes,'request_bytes':(B/'next-lemmas5-ssm.json').stat().st_size}))
