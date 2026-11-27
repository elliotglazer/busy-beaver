"""Bind the independent review and check preservation of all frozen sources."""
from pathlib import Path
import hashlib,json

HERE=Path(__file__).resolve().parent
ROOT=HERE.parent.parent
def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()
def require(b,s):
    if not b: raise ValueError(s)

freezes=[
 ('efa9840',ROOT/'efa-champion-20261127','SHA256SUMS.json','b2940d750695269fd99f0892c2b67b27cf30eb16e12ef6bf5391190c0f857bf4'),
 ('efa2779',ROOT/'efa-champion-20261127/reduced','SHA256SUMS.json','29babcff8ea2ed2efeaf460cf1a19b746e7aef6d17f116aaf33dd21e482517a1'),
 ('efa2779-bound-volume',ROOT/'efa-champion-20261127/release-volume','SHA256SUMS.json','6edb3233abb85cd71b95d10f92e867a892c5a3e24f6a74d359c8ea29f27b4285'),
 ('pra243-candidate',ROOT/'pra-champion-20261127/research/pra243','MANIFEST.json','d4dd05443ac2e1740bca4d96f813d3ed1e766c9461552aaf55a0a4c249a71a4c')
]
preserved=[]
for name,folder,mfile,pinned in freezes:
    manifest=folder/mfile
    require(sha(manifest)==pinned, 'changed manifest: '+name)
    entries=json.loads(manifest.read_bytes())['files']
    for relative,info in entries.items():
        require(sha(folder/relative)==info['sha256'], 'changed source: '+name+'/'+relative)
    preserved.append({'name':name,'manifest_sha256':pinned,'files_checked':len(entries),'all_exact':True})

inputs=[]
for p in sorted((HERE/'inputs').rglob('*')):
    if not p.is_file(): continue
    relative=p.relative_to(HERE/'inputs').as_posix()
    source=ROOT/'pra-champion-20261127/research'/relative
    require(p.read_bytes()==source.read_bytes(),'input copy differs: '+relative)
    inputs.append({'review_path':'inputs/'+relative,'source_path':'pra-champion-20261127/research/'+relative,'sha256':sha(p),'bytes':p.stat().st_size})

record={'frozen_bundles':preserved,'exact_input_copies':inputs}
(HERE/'source-preservation.json').write_text(json.dumps(record,indent=2)+'\n',encoding='utf-8',newline='\n')
files={}
for p in sorted(HERE.rglob('*')):
    if not p.is_file() or p.name=='MANIFEST.json' or '__pycache__' in p.parts: continue
    files[p.relative_to(HERE).as_posix()]={'sha256':sha(p),'bytes':p.stat().st_size}
manifest={'review':'Independent paper-level ordinary PRA calibration review of pinned PRA243',
          'reviewer':'/root/efa_champion','date':'2026-11-27',
          'conclusion':'No blocking mathematical issue found in the assigned scope.',
          'scope_limit':'No Lean proof or independent full physical-machine replay in this review.',
          'files':files}
(HERE/'MANIFEST.json').write_text(json.dumps(manifest,indent=2)+'\n',encoding='utf-8',newline='\n')
print(json.dumps({'files':len(files),'manifest_sha256':sha(HERE/'MANIFEST.json'),'preserved':preserved},indent=2))
