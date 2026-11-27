from pathlib import Path
import ast,base64,hashlib,json,zlib
R=Path(r'C:/Users/glaze/Documents/Codex/2026-11-12/k215-optimization'); B=R/'lanes/champion-lean-build'
received=Path(r'C:/Users/glaze/Downloads/champion-first-lemmas2-invocation.json').read_bytes()
r=json.loads(received); assert r['CommandId']=='93e4ab3a-fc37-40d6-a443-e105e75fa025' and r['Status']=='Success' and r['ResponseCode']==0
records=[json.loads(x.split('=',1)[1]) for x in r['StandardOutputContent'].splitlines() if x.startswith('CHECK_RESULT=')]
assert len(records)==5 and all(x['pass'] for x in records)
expected=json.loads((B/'first-lemmas-inputs.json').read_text())
assert {x['name']:x['sha256'] for x in records}==expected
(B/'first-lemmas2-invocation.json').write_bytes(received)
(B/'first-lemmas2-results.json').write_text(json.dumps(records,indent=2)+'\n',encoding='utf-8')
inputs={
 'Champion/K214/Semantic/FirstOrder/Fol.lean':('lanes/k214-lean/Semantic/Fol.lean','98e8997334f1f0d5b509b03b758058d3a5003277382dfa2f585938b2e20c1f22'),
 'Champion/EFA303/Proof/HornErasure.lean':('lanes/efa-lean/Proof/HornErasure.lean','49c9d965fd85c12236742fa4bb5af48a819216f277a8611a95b71a305c20a38c')}
DATA={}; HASHES={}
for dest,(src,h) in inputs.items():
 raw=(R/src).read_bytes();assert hashlib.sha256(raw).hexdigest()==h
 assert b'\x1a' not in raw and b'\xef\xbf\xbd' not in raw
 DATA[dest]=base64.b64encode(raw).decode();HASHES[dest]=h
 p=B/'project'/dest;p.parent.mkdir(parents=True,exist_ok=True)
 if p.exists():assert p.read_bytes()==raw
 else:p.write_bytes(raw)
audit='''module
public import Champion.K214.Semantic.FirstOrder.Fol
public import Champion.EFA303.Proof.HornErasure
#check SetTheory.Cantor.toNat_ofNat
#print axioms SetTheory.Cantor.toNat_ofNat
#check EFA303.Proof.HornErasure.full_target_iff_bare
#print axioms EFA303.Proof.HornErasure.full_target_iff_bare
#check EFA303.Proof.HornErasure.equality_conservative
#print axioms EFA303.Proof.HornErasure.equality_conservative
'''.encode()
DATA['NextLemmasAudit.lean']=base64.b64encode(audit).decode();HASHES['NextLemmasAudit.lean']=hashlib.sha256(audit).hexdigest()
s=(B/'remote_first_lemmas2.py').read_text(); lines=s.splitlines(keepends=True)
for node in sorted(ast.parse(s).body,key=lambda n:n.lineno,reverse=True):
 if isinstance(node,ast.Assign) and any(isinstance(t,ast.Name) and t.id in ('DATA','HASHES') for t in node.targets):
  name=node.targets[0].id; value=DATA if name=='DATA' else HASHES
  lines[node.lineno-1:node.end_lineno]=[name+'='+repr(value)+'\n']
s=''.join(lines).replace("OUT=Path('C:/K215Proof/Champions20261113/first-lemmas2')","OUT=Path('C:/K215Proof/Champions20261113/next-lemmas1')")
(B/'remote_next_lemmas1.py').write_text(s,encoding='utf-8')
payload=zlib.compress(s.encode(),9);remote='C:/K215Proof/Champions20261113/next-lemmas1'
launch=f'from pathlib import Path; import zlib; exec(zlib.decompress(Path("{remote}/payload.zlib").read_bytes()))'
commands=["$ErrorActionPreference = 'Stop'",f"New-Item -ItemType Directory -Force -Path '{remote}' | Out-Null",f"[IO.File]::WriteAllBytes('{remote}/payload.zlib', [Convert]::FromBase64String('{base64.b64encode(payload).decode()}'))",f"if ((Get-FileHash -LiteralPath '{remote}/payload.zlib' -Algorithm SHA256).Hash.ToLowerInvariant() -ne '{hashlib.sha256(payload).hexdigest()}') {{ throw 'Payload hash mismatch' }}",f"[IO.File]::WriteAllText('{remote}/launcher.py', '{launch}')",f"& 'C:/K215Proof/tools/python314/python.exe' '{remote}/launcher.py'","if ($LASTEXITCODE -ne 0) { throw 'Lean checks failed; evidence retained' }"]
x={'InstanceIds':['i-0d554310f02f6be10'],'DocumentName':'AWS-RunPowerShellScript','Comment':'K214 first semantic Fol port and EFA exact Horn erasure','Parameters':{'commands':commands,'executionTimeout':['900']}}
(B/'next-lemmas1-ssm.json').write_text(json.dumps(x),encoding='utf-8');(B/'next-lemmas1-inputs.json').write_text(json.dumps(HASHES,indent=2)+'\n',encoding='utf-8')
print(json.dumps({'received_checks':len(records),'received_all_pass':True,'next_inputs':HASHES,'request_bytes':(B/'next-lemmas1-ssm.json').stat().st_size}))
