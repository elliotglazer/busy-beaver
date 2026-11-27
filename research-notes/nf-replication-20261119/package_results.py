"""Package only pinned replication evidence and the supplied verification source."""
from pathlib import Path
import hashlib,json,zipfile

root=Path(__file__).resolve().parent
files=list((root/'NF_AxCount_194').rglob('*'))
chosen=['REPLICATION.txt','nf-ordinary-189.tm','nf-ordinary.sites.json',
        'independent_replay194.py','independent-replay194.json','replay_candidate.py',
        'blank_bridge.py','nf-ordinary189-blank55.json','phase_search.py',
        'phase_kernel.c','phase_kernel.dll','extended_contracts.py',
        'extended-counting194.json','extended-nf-ordinary189.json',
        'nf-ordinary-phase-search-1876-8000.json',
        'counting-calibration/REPORT.md',
        'nf-layout-review/PHYSICAL-BRIDGE.md','nf-layout-review/DIRECT-NF192.md',
        'nf-layout-review/SCALAR-FREE.md','nf-layout-review/geometry.py',
        'nf-counting-minus-scalar/REPORT.md','nf-counting-minus-scalar/SATURATED-K.md',
        'nf-counting-minus-scalar/rotation-summary.json',
        'nf-counting-minus-scalar/cut.py','nf-counting-minus-scalar/cut.sites.json',
        'nf-counting-minus-scalar/ordinary_check.py','nf-counting-minus-scalar/full_frames.py',
        'nf-counting-minus-scalar/native-pair189.sites.json',
        'nf-counting-minus-scalar/native-pair189-reuse-trimmed.tm',
        'nf-counting-minus-scalar/native-pair189-reuse-trimmed.tm.frames.json']
files += [root/p for p in chosen]
files=sorted(set(f for f in files if f.is_file()),key=lambda f:f.relative_to(root).as_posix())
manifest={}
for f in files:
    assert f.resolve().is_relative_to(root.resolve()) and not f.is_symlink()
    manifest[f.relative_to(root).as_posix()]={'bytes':f.stat().st_size,'sha256':hashlib.sha256(f.read_bytes()).hexdigest()}
for p in chosen:assert p in manifest,p
manifest_path=root/'REPLICATION-MANIFEST.json'
manifest_path.write_text(json.dumps({'status':'Counting194 replicated; independent ordinaryNF189; NF187 unresolved','files':manifest},indent=2)+'\n')
archive=root/'NF189_Counting194_Replication_20261119.zip'
with zipfile.ZipFile(archive,'w',compression=zipfile.ZIP_DEFLATED,compresslevel=9) as z:
    for f in files+[manifest_path]:z.write(f,f.relative_to(root).as_posix())
with zipfile.ZipFile(archive) as z:
    assert z.testzip() is None
    for p,m in manifest.items():assert hashlib.sha256(z.read(p)).hexdigest()==m['sha256'],p
print(json.dumps({'archive':str(archive),'files':len(files)+1,'bytes':archive.stat().st_size,'sha256':hashlib.sha256(archive.read_bytes()).hexdigest()}))
