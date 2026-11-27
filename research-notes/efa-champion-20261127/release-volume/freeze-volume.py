from pathlib import Path
import hashlib,json
v=Path(__file__).resolve().parent;base=v.parent;red=base/'reduced'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
for where in [base,red]:
    frozen=json.loads((where/'SHA256SUMS.json').read_text(encoding='utf-8'))
    for rel,entry in frozen['files'].items():assert sha(where/rel)==entry['sha256'],('changed frozen input',where,rel)
for rel in ['efa9840.tex','efa9840.pdf','clauses.tex']:assert (v/rel).read_bytes()==(base/rel).read_bytes()
for rel in ['efa2779.tex','efa2779.pdf','efa2779.tm','partial-certificate.json']:assert (v/rel).read_bytes()==(red/rel).read_bytes()
assert (v/'baseline-SHA256SUMS.json').read_bytes()==(base/'SHA256SUMS.json').read_bytes()
assert (v/'reduced-SHA256SUMS.json').read_bytes()==(red/'SHA256SUMS.json').read_bytes()
files={}
for p in sorted(v.rglob('*')):
    if not p.is_file():continue
    rel=p.relative_to(v)
    if '__pycache__' in rel.parts or p.suffix.lower() in {'.png','.pyc'} or rel.as_posix()=='SHA256SUMS.json':continue
    files[rel.as_posix()]={'sha256':sha(p),'bytes':p.stat().st_size}
out={'bundle':'EFA2779 complete proof volume,2026-11-27','copied_inputs_byte_identical':True,'baseline_and_reduced_freezes_unchanged':True,'excluded':['SHA256SUMS.json itself','rendered preview PNGs','Python caches'],'files':files}
(v/'SHA256SUMS.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf-8')
print(json.dumps({'files':len(files),'manifest':sha(v/'SHA256SUMS.json'),'tex':sha(v/'efa2779-complete.tex'),'pdf':sha(v/'efa2779-complete.pdf'),'copied_inputs_byte_identical':True,'baseline_and_reduced_freezes_unchanged':True},indent=2))