from pathlib import Path
import ast,base64,hashlib,json,zlib,datetime
R=Path(r'C:/Users/glaze/Documents/Codex/2026-11-12/k215-optimization'); B=R/'lanes/champion-lean-build'
sha=lambda b:hashlib.sha256(b).hexdigest()
items=[
('lanes/k214-lean/Semantic/Calculus.lean','Champion/K214/Semantic/FirstOrder/Calculus.lean','05ae0364117d515991be16865879a70e5b0a8a631a6e3df6d5981265120ebca4'),
('lanes/efa-lean/Proof/HornErasure.lean','Champion/EFA303/Proof/HornErasure.lean','95d47e04b36f28344d04a0b2ece71063e5d8670fe6a2028a464872664729e7f6'),
('lanes/pra-lean/Proof/FiniteExpansion.lean','Champion/PRA243/Proof/FiniteExpansion.lean','619d18e757561177d49f403866eb954e6509294a5d0184f0ab732e26647ca118')]
meta=json.loads((R/'lanes/k214-lean/Semantic/Calculus-port.json').read_text())
manifest=json.loads((B/'semantic-reference/manifest.json').read_text())
# Find the pinned source directly under the already-downloaded reference tree.
refs=list((B/'semantic-reference').rglob('Calculus.lean'))
refs=[p for p in refs if sha(p.read_bytes())==meta['source_sha256']]
assert len(refs)==1,refs
sl=refs[0].read_text().splitlines(); pl=(R/items[0][0]).read_text().splitlines()
for a,b in meta['retained_line_mapping']: assert sl[a-1]==pl[b-1],(a,b)
expected=meta['added_wrapper']+'\n'.join(line for i,line in enumerate(sl,1) if i!=21 and not 33<=i<=55)+'\n'
assert expected==(R/items[0][0]).read_text()
old=(B/'project/Champion/EFA303/Proof/HornErasure.lean').read_text();new=(R/items[1][0]).read_text()
prefix='def Bare.toFull';suffix='/-- The extra formula constructors'
assert old.split(prefix)[0]==new.split(prefix)[0]
assert old.split(suffix)[1]==new.split(suffix)[1]
DATA={};HASHES={}
for src,name,h in items:
 raw=(R/src).read_bytes();assert sha(raw)==h,(src,sha(raw));assert b'\x1a' not in raw and b'\xef\xbf\xbd' not in raw
 dst=B/'project'/name;dst.parent.mkdir(parents=True,exist_ok=True);dst.write_bytes(raw)
 DATA[name]=base64.b64encode(raw).decode();HASHES[name]=h
probes={
'FolCalculusAudit.lean':'''module
public import Champion.K214.Semantic.FirstOrder.Calculus
#print axioms SetTheory.Cantor.toNat_ofNat
#print axioms SetTheory.rename_id
#print axioms SetTheory.Sat_rename
#print axioms SetTheory.extract
#check @SetTheory.Prov_weaken
#print axioms SetTheory.Prov_weaken
#check @SetTheory.Prov_rename
#print axioms SetTheory.Prov_rename
#check @SetTheory.Prov_cut
#print axioms SetTheory.Prov_cut
#check @SetTheory.soundness
#print axioms SetTheory.soundness
''',
'EFAErasureAudit.lean':'''module
public import Champion.EFA303.Proof.HornErasure
#check @EFA303.Proof.HornErasure.full_target_iff_bare
#print axioms EFA303.Proof.HornErasure.full_target_iff_bare
#check @EFA303.Proof.HornErasure.equality_conservative
#print axioms EFA303.Proof.HornErasure.equality_conservative
''',
'PRAExpansionAudit.lean':'''module
public import Champion.PRA243.Proof.FiniteExpansion
#check @PRA243.Herbrand.Expansion.merge_dominates
#print axioms PRA243.Herbrand.Expansion.merge_dominates
#check @PRA243.Herbrand.Expansion.existential_only
#print axioms PRA243.Herbrand.Expansion.existential_only
'''}
for name,source in probes.items():
 raw=source.encode();DATA[name]=base64.b64encode(raw).decode();HASHES[name]=sha(raw)
s=(B/'remote_next_lemmas2.py').read_text();lines=s.splitlines(keepends=True)
for node in sorted(ast.parse(s).body,key=lambda n:n.lineno,reverse=True):
 if isinstance(node,ast.Assign) and any(isinstance(t,ast.Name) and t.id in ('DATA','HASHES') for t in node.targets):
  name=node.targets[0].id;lines[node.lineno-1:node.end_lineno]=[name+'='+repr(DATA if name=='DATA' else HASHES)+'\n']
s=''.join(lines).replace("OUT=Path('C:/K215Proof/Champions20261113/next-lemmas2')","OUT=Path('C:/K215Proof/Champions20261113/next-lemmas3')")
(B/'remote_next_lemmas3.py').write_text(s,encoding='utf-8');payload=zlib.compress(s.encode(),9);remote='C:/K215Proof/Champions20261113/next-lemmas3'
launch=f'from pathlib import Path; import zlib; exec(zlib.decompress(Path("{remote}/payload.zlib").read_bytes()))'
commands=["$ErrorActionPreference = 'Stop'",f"New-Item -ItemType Directory -Force -Path '{remote}' | Out-Null",f"[IO.File]::WriteAllBytes('{remote}/payload.zlib', [Convert]::FromBase64String('{base64.b64encode(payload).decode()}'))",f"if ((Get-FileHash -LiteralPath '{remote}/payload.zlib' -Algorithm SHA256).Hash.ToLowerInvariant() -ne '{sha(payload)}') {{ throw 'Payload hash mismatch' }}",f"[IO.File]::WriteAllText('{remote}/launcher.py', '{launch}')",f"& 'C:/K215Proof/tools/python314/python.exe' '{remote}/launcher.py'","if ($LASTEXITCODE -ne 0) { throw 'Lean checks failed; evidence retained' }"]
x={'InstanceIds':['i-0d554310f02f6be10'],'DocumentName':'AWS-RunPowerShellScript','Comment':'K214 Calculus, EFA erasure structural recursion, PRA finite expansion and axiom checks','Parameters':{'commands':commands,'executionTimeout':['900']}}
(B/'next-lemmas3-ssm.json').write_text(json.dumps(x),encoding='utf-8');(B/'next-lemmas3-inputs.json').write_text(json.dumps(HASHES,indent=2)+'\n',encoding='utf-8')
review={'utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'status':'PASS_SOURCE_DIFF','source_sha256':meta['source_sha256'],'port_sha256':meta['port_sha256'],'retained_lines_checked':len(meta['retained_line_mapping']),'omissions':[[33,55]],'import_map':meta['import_map'],'added_wrapper':meta['added_wrapper'],'new_assumptions':False,'compiled':False}
(R/'review/k214-calculus-port-review.json').write_text(json.dumps(review,indent=2)+'\n')
print(json.dumps({'inputs':HASHES,'request_bytes':(B/'next-lemmas3-ssm.json').stat().st_size,'source_review':'PASS','cached_Fol_reused':True}))
