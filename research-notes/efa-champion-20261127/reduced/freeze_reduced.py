from pathlib import Path
import hashlib,json
root=Path(__file__).resolve().parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
base=root.parent
old=json.loads((base/'SHA256SUMS.json').read_text(encoding='utf-8'))
for rel,info in old['files'].items():
    assert sha(base/rel)==info['sha256'],('frozen baseline changed',rel)
assert (root/'independent-review/receipt.json').read_bytes()==(root/'independent-review/receipt-local.json').read_bytes()
files={}
for p in sorted(root.rglob('*')):
    if not p.is_file():continue
    rel=p.relative_to(root)
    if '__pycache__' in rel.parts or p.suffix.lower() in {'.png','.pyc'} or rel.as_posix()=='SHA256SUMS.json':continue
    files[rel.as_posix()]={'sha256':sha(p),'bytes':p.stat().st_size}
inputs={rel:sha(base/rel) for rel in ['SHA256SUMS.json','efa9840.tex','efa9840.pdf','rules.py','rom/spec.json','rom/stored.mjs','rom/table.mjs','rom/check-core.mjs']}
out={'bundle':'EFA2779 reduced physical compiler, 2026-11-27','status':'Author paper with independent ordinary-calibration and physical-projection review; publication by parent','baseline_inputs':inputs,'excluded':['SHA256SUMS.json itself','PDF preview PNGs','Python bytecode caches'],'files':files}
(root/'SHA256SUMS.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf-8')
print(json.dumps({'files':len(files),'manifest':sha(root/'SHA256SUMS.json'),'baseline_manifest':inputs['SHA256SUMS.json'],'table':files['efa2779.tm']['sha256'],'tex':files['efa2779.tex']['sha256'],'pdf':files['efa2779.pdf']['sha256'],'review_receipt':files['independent-review/receipt.json']['sha256'],'baseline_unchanged':True,'independent_replay_identical':True},indent=2))