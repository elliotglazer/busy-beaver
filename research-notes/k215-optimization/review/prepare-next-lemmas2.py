from pathlib import Path
import ast,base64,hashlib,json,zlib
R=Path(r'C:/Users/glaze/Documents/Codex/2026-11-12/k215-optimization'); B=R/'lanes/champion-lean-build'
s=(B/'remote_next_lemmas1.py').read_text();DATA={};HASHES={}
raw=(R/'lanes/efa-lean/Proof/HornErasure.lean').read_bytes();h=hashlib.sha256(raw).hexdigest();assert h=='338d7996d97777bdf125d82d3cd5fadccdbd6ff4c219464ca478b5c869108701'
old=(B/'project/Champion/EFA303/Proof/HornErasure.lean').read_bytes()
assert raw==old.replace(b'| @axiom ', '| @«axiom» '.encode())
(B/'project/Champion/EFA303/Proof/HornErasure.lean').write_bytes(raw)
DATA['Champion/EFA303/Proof/HornErasure.lean']=base64.b64encode(raw).decode();HASHES['Champion/EFA303/Proof/HornErasure.lean']=h
probes={
'PRAHauptsatzProbe.lean':'''module
public import Foundation.FirstOrder.LK.Hauptsatz
#check @FFL.FirstOrder.LK.Derivation.Canonical.hauptsatz
#print axioms FFL.FirstOrder.LK.Derivation.Canonical.hauptsatz
''',
'NextLemmasAudit.lean':'''module
public import Champion.K214.Semantic.FirstOrder.Fol
public import Champion.EFA303.Proof.HornErasure
#print axioms SetTheory.Cantor.toNat_ofNat
#print axioms SetTheory.rename_id
#print axioms SetTheory.Sat_rename
#print axioms SetTheory.extract
#check EFA303.Proof.HornErasure.full_target_iff_bare
#print axioms EFA303.Proof.HornErasure.full_target_iff_bare
#check EFA303.Proof.HornErasure.equality_conservative
#print axioms EFA303.Proof.HornErasure.equality_conservative
'''}
for name,text in probes.items():
 raw=text.encode();DATA[name]=base64.b64encode(raw).decode();HASHES[name]=hashlib.sha256(raw).hexdigest()
lines=s.splitlines(keepends=True)
for node in sorted(ast.parse(s).body,key=lambda n:n.lineno,reverse=True):
 if isinstance(node,ast.Assign) and any(isinstance(t,ast.Name) and t.id in ('DATA','HASHES') for t in node.targets):
  name=node.targets[0].id;lines[node.lineno-1:node.end_lineno]=[name+'='+repr(DATA if name=='DATA' else HASHES)+'\n']
s=''.join(lines).replace("OUT=Path('C:/K215Proof/Champions20261113/next-lemmas1')","OUT=Path('C:/K215Proof/Champions20261113/next-lemmas2')")
s=s.replace('cache_sources=[','cache_sources=[\n (\'Champion/K214/Semantic/FirstOrder/Fol\',Path(\'C:/K215Proof/Champions20261113/next-lemmas1\'),\'98e8997334f1f0d5b509b03b758058d3a5003277382dfa2f585938b2e20c1f22\'),')
(B/'remote_next_lemmas2.py').write_text(s,encoding='utf-8');payload=zlib.compress(s.encode(),9);remote='C:/K215Proof/Champions20261113/next-lemmas2'
launch=f'from pathlib import Path; import zlib; exec(zlib.decompress(Path("{remote}/payload.zlib").read_bytes()))'
commands=["$ErrorActionPreference = 'Stop'",f"New-Item -ItemType Directory -Force -Path '{remote}' | Out-Null",f"[IO.File]::WriteAllBytes('{remote}/payload.zlib', [Convert]::FromBase64String('{base64.b64encode(payload).decode()}'))",f"if ((Get-FileHash -LiteralPath '{remote}/payload.zlib' -Algorithm SHA256).Hash.ToLowerInvariant() -ne '{hashlib.sha256(payload).hexdigest()}') {{ throw 'Payload hash mismatch' }}",f"[IO.File]::WriteAllText('{remote}/launcher.py', '{launch}')",f"& 'C:/K215Proof/tools/python314/python.exe' '{remote}/launcher.py'","if ($LASTEXITCODE -ne 0) { throw 'Lean checks failed; evidence retained' }"]
x={'InstanceIds':['i-0d554310f02f6be10'],'DocumentName':'AWS-RunPowerShellScript','Comment':'EFA erasure syntax repair, Fol axioms, existing PRA cut elimination probe','Parameters':{'commands':commands,'executionTimeout':['900']}}
(B/'next-lemmas2-ssm.json').write_text(json.dumps(x),encoding='utf-8');(B/'next-lemmas2-inputs.json').write_text(json.dumps(HASHES,indent=2)+'\n',encoding='utf-8')
print(json.dumps({'inputs':HASHES,'request_bytes':(B/'next-lemmas2-ssm.json').stat().st_size,'cached_Fol_reused':True}))
