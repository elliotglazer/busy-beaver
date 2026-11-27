"""Freeze a read-only review inventory; later reduced-backend research is separate."""
from pathlib import Path
import hashlib,json,sys,platform
root=Path(__file__).resolve().parent
excluded_dirs={'__pycache__','reduced'}
files={}
for p in sorted(root.rglob('*')):
    if not p.is_file():continue
    r=p.relative_to(root)
    if any(x in excluded_dirs for x in r.parts) or p.suffix.lower() in {'.png','.pyc'} or r.as_posix()=='SHA256SUMS.json':continue
    files[r.as_posix()]={'sha256':hashlib.sha256(p.read_bytes()).hexdigest(),'bytes':p.stat().st_size}
out={'bundle':'EFA9840 direct ordinary EFA1, 2026-11-27 author paper and finite evidence','exclusions':['SHA256SUMS.json itself','__pycache__/**','*.pyc','PDF preview *.png','future reduced/** experiments'],'files':files}
(root/'SHA256SUMS.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf-8')
print(json.dumps({'files':len(files),'manifest_sha256':hashlib.sha256((root/'SHA256SUMS.json').read_bytes()).hexdigest(),'tex':files['efa9840.tex']['sha256'],'pdf':files['efa9840.pdf']['sha256'],'clauses':files['clauses.tex']['sha256'],'table':files['rom/ordinary-rom.tm']['sha256']},indent=2))