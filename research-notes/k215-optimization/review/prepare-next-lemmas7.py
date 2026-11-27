from pathlib import Path
import ast,base64,hashlib,json,zlib
R=Path(r'C:/Users/glaze/Documents/Codex/2026-11-12/k215-optimization');B=R/'lanes/champion-lean-build';sha=lambda b:hashlib.sha256(b).hexdigest();data={};hashes={}
items=[('lanes/efa-lean/Proof/IdentityAdapters.lean','Champion/EFA303/Proof/IdentityAdapters.lean','f383454b4b7ee7164966bfde997be85bae89a0b1b7d720e5d0d946f1b938f74b'),('lanes/pra-lean/Proof/DefaultExpansion.lean','Champion/PRA243/Proof/DefaultExpansion.lean','65dcb80d5a2b43317c1c52f9c294e6936e5412cf8a6b9b2d06a9565c0cbe2cc2')]
for src,name,h in items:
 raw=(R/src).read_bytes();assert sha(raw)==h;dest=B/'project'/name;dest.parent.mkdir(parents=True,exist_ok=True);dest.write_bytes(raw);data[name]=base64.b64encode(raw).decode();hashes[name]=h
for name,mod,exports in [('IdentityAdaptersAudit.lean','Champion.EFA303.Proof.IdentityAdapters',['EFA303.Proof.IdentityAdapters.'+n for n in ['row1','row6','row8','row10','row11','row19']]),('DefaultExpansionAudit.lean','Champion.PRA243.Proof.DefaultExpansion',['PRA243.Herbrand.Expansion.defaultExpansion','PRA243.Herbrand.Expansion.default_exs_reading','PRA243.Herbrand.ContextExpansion.valid_weaken'])]:
 raw=('module\npublic import '+mod+'\n'+''.join('#check @'+n+'\n#print axioms '+n+'\n' for n in exports)).encode();data[name]=base64.b64encode(raw).decode();hashes[name]=sha(raw)
s=(B/'remote_next_lemmas5.py').read_text();lines=s.splitlines(keepends=True)
for n in sorted(ast.parse(s).body,key=lambda n:n.lineno,reverse=True):
 if isinstance(n,ast.Assign) and getattr(n.targets[0],'id',None) in ('DATA','HASHES'):
  key=n.targets[0].id;lines[n.lineno-1:n.end_lineno]=[key+'='+repr(data if key=='DATA' else hashes)+'\n']
s=''.join(lines).replace("OUT=Path('C:/K215Proof/Champions20261113/next-lemmas5')","OUT=Path('C:/K215Proof/Champions20261113/next-lemmas7')")
s=s.replace('cache_sources=[',"cache_sources=[\n ('Champion/EFA303/Proof/BareIdentity',Path('C:/K215Proof/Champions20261113/next-lemmas5'),'10d6522b550f45a315d5efe172ce822007a65afd2712a002de66a8a26703d7a6'),\n ('Champion/PRA243/Proof/ContextExpansion',Path('C:/K215Proof/Champions20261113/next-lemmas5'),'baeb40bc2d3dbb2235df66a64210f838917a589443ae5e6b5b520cd2d0ef3193'),")
(B/'remote_next_lemmas7.py').write_text(s);payload=zlib.compress(s.encode(),9);remote='C:/K215Proof/Champions20261113/next-lemmas7';launch=f'from pathlib import Path; import zlib; exec(zlib.decompress(Path("{remote}/payload.zlib").read_bytes()))'
commands=["$ErrorActionPreference = 'Stop'",f"New-Item -ItemType Directory -Force -Path '{remote}' | Out-Null",f"[IO.File]::WriteAllBytes('{remote}/payload.zlib', [Convert]::FromBase64String('{base64.b64encode(payload).decode()}'))",f"if ((Get-FileHash -LiteralPath '{remote}/payload.zlib' -Algorithm SHA256).Hash.ToLowerInvariant() -ne '{sha(payload)}') {{ throw 'Payload hash mismatch' }}",f"[IO.File]::WriteAllText('{remote}/launcher.py', '{launch}')",f"& 'C:/K215Proof/tools/python314/python.exe' '{remote}/launcher.py'","if ($LASTEXITCODE -ne 0) { throw 'Lean checks failed; evidence retained' }"]
x={'InstanceIds':['i-0d554310f02f6be10'],'DocumentName':'AWS-RunPowerShellScript','Comment':'EFA changed-row adapters and PRA default/weakening, exact type and axiom audits','Parameters':{'commands':commands,'executionTimeout':['900']}}
(B/'next-lemmas7-ssm.json').write_text(json.dumps(x));(B/'next-lemmas7-inputs.json').write_text(json.dumps(hashes,indent=2)+'\n');print(json.dumps({'inputs':hashes,'request_bytes':(B/'next-lemmas7-ssm.json').stat().st_size}))
