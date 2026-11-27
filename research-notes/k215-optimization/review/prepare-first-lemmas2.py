from pathlib import Path
import base64,hashlib,json,zlib
R=Path(r'C:/Users/glaze/Documents/Codex/2026-11-12/k215-optimization')
B=R/'lanes/champion-lean-build'
s=(B/'remote_first_lemmas.py').read_text()
old="OUT=Path('C:/K215Proof/Champions20261113/first-lemmas');OUT.mkdir(parents=True,exist_ok=True)"
new="OUT=Path('C:/K215Proof/Champions20261113/first-lemmas2');OUT.mkdir(parents=True,exist_ok=True)"
assert s.count(old)==1
s=s.replace(old,new)
insert='''
# A module search root shadows later roots at the namespace directory. Stage
# the exact already compiled definitions alongside these new leaf modules.
cache_sources=[
 ('Champion/K214/Meaning',Path('C:/K215Proof/Champions20261113/final-layout'),'587857d18aac43823429ea6e69f7b4b6c807c5f7e2b45b6f1d2f009d0a679f56'),
 ('Champion/EFA303/Meaning',Path('C:/K215Proof/Champions20261113/final-layout'),'7c8d1171c84d1179f2846df73550b03c836ee1582586df1b7119fc709a756efe'),
 ('Champion/PRA243/Meaning',Path('C:/K215Proof/Champions20261113/final-layout'),'4a42a573f519c809de9b7aa8bdb347468ce1ea210786d155b5084101f7ca8fb2'),
]
staged=[]
for stem,base,expected in cache_sources:
 src=base/(stem+'.lean')
 assert hashlib.sha256(src.read_bytes()).hexdigest()==expected, str(src)
 assert (base/(stem+'.olean')).is_file(),stem
 for suffix in ['.lean','.olean','.olean.private','.olean.server','.ir','.ilean']:
  src=base/(stem+suffix)
  if src.is_file():
   dst=OUT/(stem+suffix);dst.parent.mkdir(parents=True,exist_ok=True)
   if dst.exists(): assert dst.read_bytes()==src.read_bytes()
   else: shutil.copyfile(src,dst)
   staged.append({'path':str(dst),'sha256':hashlib.sha256(dst.read_bytes()).hexdigest(),'bytes':dst.stat().st_size})
(OUT/'staged-caches.json').write_text(json.dumps(staged,indent=2)+'\\n')
'''
needle="env['PATH']=str(TOOL/'bin')+';'+str(GIT.parent)+';'+env.get('PATH','')"
assert s.count(needle)==1
s=s.replace(needle,insert+'\n'+needle)
(B/'remote_first_lemmas2.py').write_text(s,encoding='utf-8')
payload=zlib.compress(s.encode('utf-8'),9)
remote='C:/K215Proof/Champions20261113/first-lemmas2'
launch=f'from pathlib import Path; import zlib; exec(zlib.decompress(Path("{remote}/payload.zlib").read_bytes()))'
commands=["$ErrorActionPreference = 'Stop'",f"New-Item -ItemType Directory -Force -Path '{remote}' | Out-Null",f"[IO.File]::WriteAllBytes('{remote}/payload.zlib', [Convert]::FromBase64String('{base64.b64encode(payload).decode()}'))",f"if ((Get-FileHash -LiteralPath '{remote}/payload.zlib' -Algorithm SHA256).Hash.ToLowerInvariant() -ne '{hashlib.sha256(payload).hexdigest()}') {{ throw 'Payload hash mismatch' }}",f"[IO.File]::WriteAllText('{remote}/launcher.py', '{launch}')",f"& 'C:/K215Proof/tools/python314/python.exe' '{remote}/launcher.py'", "if ($LASTEXITCODE -ne 0) { throw 'Lean checks failed; evidence retained' }"]
x={'InstanceIds':['i-0d554310f02f6be10'],'DocumentName':'AWS-RunPowerShellScript','Comment':'Champion first lemmas with exact compiled Meaning caches','Parameters':{'commands':commands,'executionTimeout':['900']}}
(B/'first-lemmas2-ssm.json').write_text(json.dumps(x),encoding='utf-8')
print(json.dumps({'payload_bytes':len(payload),'request_bytes':(B/'first-lemmas2-ssm.json').stat().st_size,'staged_definitions':3,'source_changes':0}))
