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
m=json.loads((R/'lanes/k214-lean/Semantic/Code254-port.json').read_text(encoding='utf-8'))
src=(B/'semantic-reference'/m['source']).read_bytes();raw=(R/m['port_path']).read_bytes()
assert sha(src)==m['source_sha256'];assert sha(raw)==m['port_sha256']
assert raw.decode()==m['added_wrapper']+''.join(l for i,l in enumerate(src.decode().splitlines(keepends=True),1) if i not in m['replaced_import_lines'])
add(m['intended_module'].replace('.','/')+'.lean',raw);audit('Code254Audit.lean',m['intended_module'],m['suggested_axiom_probes'])
for stem in ['IdentityTransport']:
 m=json.loads((R/('lanes/efa-lean/'+stem+'-build-request.json')).read_text(encoding='utf-8'));raw=(R/m['source_path']).read_bytes();assert sha(raw)==m['sha256']
 for p in m['source_pins']:assert sha((R/p['path']).read_bytes())==p['sha256'],p['path']
 add(m['module'].replace('.','/')+'.lean',raw);audit(stem+'Audit.lean',m['module'],m['exports'])
m=json.loads((R/'lanes/pra-lean/local-expansion-rules-module.json').read_text(encoding='utf-8'))
raw=Path(m['path']).read_bytes();assert sha(raw)==m['sha256']
for k in ['source','secondary_source']:
 p=Path(m[k]['path']);assert sha(p.read_bytes())==m[k]['sha256']
add(m['module'].replace('.','/')+'.lean',raw);audit('LocalExpansionRulesAudit.lean',m['module'],m['audit_exports'])
s=(B/'remote_next_lemmas13.py').read_text(encoding='utf-8');lines=s.splitlines(keepends=True)
for n in sorted(ast.parse(s).body,key=lambda n:n.lineno,reverse=True):
 if isinstance(n,ast.Assign) and getattr(n.targets[0],'id',None) in ('DATA','HASHES'):
  key=n.targets[0].id;lines[n.lineno-1:n.end_lineno]=[key+'='+repr(DATA if key=='DATA' else HASHES)+'\n']
s=''.join(lines).replace("OUT=Path('C:/K215Proof/Champions20261113/next-lemmas13')","OUT=Path('C:/K215Proof/Champions20261113/next-lemmas14')")
s=s.replace('cache_sources=[',"cache_sources=[\n ('Champion/K214/Semantic/BusyBeaver/ZFC/TarskiFalsity',Path('C:/K215Proof/Champions20261113/next-lemmas13'),'7ca2511cd972f35befa60938cb61a2f6a603efbeafecbb75bbc44524a9bcb072'),\n")
(B/'remote_next_lemmas14.py').write_text(s,encoding='utf-8');payload=zlib.compress(s.encode(),9);remote='C:/K215Proof/Champions20261113/next-lemmas14'
launch=f'from pathlib import Path; import zlib; exec(zlib.decompress(Path("{remote}/payload.zlib").read_bytes()))'
commands=["$ErrorActionPreference = 'Stop'",f"New-Item -ItemType Directory -Force -Path '{remote}' | Out-Null",f"[IO.File]::WriteAllBytes('{remote}/payload.zlib', [Convert]::FromBase64String('{base64.b64encode(payload).decode()}'))",f"if ((Get-FileHash -LiteralPath '{remote}/payload.zlib' -Algorithm SHA256).Hash.ToLowerInvariant() -ne '{sha(payload)}') {{ throw 'Payload hash mismatch' }}",f"[IO.File]::WriteAllText('{remote}/launcher.py', '{launch}')",f"& 'C:/K215Proof/tools/python314/python.exe' '{remote}/launcher.py'","if ($LASTEXITCODE -ne 0) { throw 'Lean checks failed; evidence retained' }"]
x={'InstanceIds':['i-0d554310f02f6be10'],'DocumentName':'AWS-RunPowerShellScript','Comment':'K214 numeric decoding, EFA proof transport and PRA extraction rules','Parameters':{'commands':commands,'executionTimeout':['900']}}
p=B/'next-lemmas14-ssm.json';p.write_text(json.dumps(x),encoding='utf-8');(B/'next-lemmas14-inputs.json').write_text(json.dumps(HASHES,indent=2)+'\n',encoding='utf-8')
print(json.dumps({'request':str(p),'sha256':sha(p.read_bytes()),'bytes':p.stat().st_size,'inputs':HASHES},indent=2))
