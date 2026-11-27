from pathlib import Path
import ast,base64,hashlib,json,zlib,datetime
R=Path('C:/Users/glaze/Documents/Codex/2026-11-12/k215-optimization');B=R/'lanes/champion-lean-build'
sha=lambda b:hashlib.sha256(b).hexdigest()
DATA={};HASHES={}
def add(name,raw):
 txt=raw.decode('utf-8');assert '\ufffd' not in txt
 p=B/'project'/name;p.parent.mkdir(exist_ok=True,parents=True);p.write_bytes(raw)
 DATA[name]=base64.b64encode(raw).decode();HASHES[name]=sha(raw)
def audit(name,mod,exports):
 add(name,('module\npublic import '+mod+'\n'+''.join('#check @'+x+'\n#print axioms '+x+'\n' for x in exports)).encode())
m=json.loads((R/'lanes/k214-lean/Semantic/TarskiComplete-port.json').read_text(encoding='utf-8'))
src=(B/'semantic-reference'/m['source']).read_bytes();raw=(R/m['port_path']).read_bytes()
assert sha(src)==m['source_sha256'];assert sha(raw)==m['port_sha256']
assert raw.decode()==m['added_wrapper']+''.join(l for i,l in enumerate(src.decode().splitlines(keepends=True),1) if i not in m['replaced_import_lines'])
add(m['intended_module'].replace('.','/')+'.lean',raw);audit('TarskiCompleteAudit.lean',m['intended_module'],m['suggested_axiom_probes'])
for stem in ['RawIdentity']:
 m=json.loads((R/('lanes/efa-lean/'+stem+'-build-request.json')).read_text(encoding='utf-8'));raw=(R/m['source_path']).read_bytes();assert sha(raw)==m['sha256']
 for p in m['source_pins']:assert sha((R/p['path']).read_bytes())==p['sha256'],p['path']
 add(m['module'].replace('.','/')+'.lean',raw);audit(stem+'Audit.lean',m['module'],m['exports'])
raw=(R/'lanes/pra-lean/Proof/OccurrenceAlignment.lean').read_bytes();assert sha(raw)=='ef49eff2a32ebba0b651a2ffb7cd374a408b5f68e3b7b3d692dbce5fe5c2e181'
add('Champion/PRA243/Proof/OccurrenceAlignment.lean',raw);audit('OccurrenceAlignmentAudit.lean','Champion.PRA243.Proof.OccurrenceAlignment',['PRA243.Herbrand.ContextExpansion.'+x for x in ['select','select_holds','align','align_holds','align_valid']])
s=(B/'remote_next_lemmas10.py').read_text(encoding='utf-8');lines=s.splitlines(keepends=True)
for n in sorted(ast.parse(s).body,key=lambda n:n.lineno,reverse=True):
 if isinstance(n,ast.Assign) and getattr(n.targets[0],'id',None) in ('DATA','HASHES'):
  key=n.targets[0].id;lines[n.lineno-1:n.end_lineno]=[key+'='+repr(DATA if key=='DATA' else HASHES)+'\n']
s=''.join(lines).replace("OUT=Path('C:/K215Proof/Champions20261113/next-lemmas10')","OUT=Path('C:/K215Proof/Champions20261113/next-lemmas11')")
s=s.replace('cache_sources=[',"cache_sources=[\n ('Champion/K214/Semantic/BusyBeaver/ZFC/TarskiClean',Path('C:/K215Proof/Champions20261113/next-lemmas10'),'30eeadfb979bcb3214d31c5fa5e893ddc91dd0af27c2d057a871fbbd874a31c1'),\n")
(B/'remote_next_lemmas11.py').write_text(s,encoding='utf-8');payload=zlib.compress(s.encode(),9);remote='C:/K215Proof/Champions20261113/next-lemmas11'
launch=f'from pathlib import Path; import zlib; exec(zlib.decompress(Path("{remote}/payload.zlib").read_bytes()))'
commands=["$ErrorActionPreference = 'Stop'",f"New-Item -ItemType Directory -Force -Path '{remote}' | Out-Null",f"[IO.File]::WriteAllBytes('{remote}/payload.zlib', [Convert]::FromBase64String('{base64.b64encode(payload).decode()}'))",f"if ((Get-FileHash -LiteralPath '{remote}/payload.zlib' -Algorithm SHA256).Hash.ToLowerInvariant() -ne '{sha(payload)}') {{ throw 'Payload hash mismatch' }}",f"[IO.File]::WriteAllText('{remote}/launcher.py', '{launch}')",f"& 'C:/K215Proof/tools/python314/python.exe' '{remote}/launcher.py'","if ($LASTEXITCODE -ne 0) { throw 'Lean checks failed; evidence retained' }"]
x={'InstanceIds':['i-0d554310f02f6be10'],'DocumentName':'AWS-RunPowerShellScript','Comment':'K214 conditional completeness and repaired EFA/PRA proof modules','Parameters':{'commands':commands,'executionTimeout':['900']}}
p=B/'next-lemmas11-ssm.json';p.write_text(json.dumps(x),encoding='utf-8');(B/'next-lemmas11-inputs.json').write_text(json.dumps(HASHES,indent=2)+'\n',encoding='utf-8')
print(json.dumps({'request':str(p),'sha256':sha(p.read_bytes()),'bytes':p.stat().st_size,'inputs':HASHES},indent=2))
