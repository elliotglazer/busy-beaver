"""Hash only the finite candidate package, plus the original drafting sources used to build its TeX."""
from pathlib import Path
import hashlib,json
b=Path(__file__).resolve().parent
lane=b.parents[1]
def record(p):return {'bytes':p.stat().st_size,'sha256':hashlib.sha256(p.read_bytes()).hexdigest()}
files={};src={}
for p in sorted(b.rglob('*')):
 if not p.is_file():continue
 if p.name in ('MANIFEST.json','pra243.aux','pra243.out') or '__pycache__' in p.parts:continue
 files[p.relative_to(b).as_posix()]=record(p)
for n in ('PROOF.md','research/HERBRAND-PRA.md','research/PRA243-WITNESS-EXTRACTION.md'):
 src[n]=record(lane/n)
obj={'candidate':'PRA243-0.1','status':'authored proof, independent combined review pending','manifest_root':'research/pra243',
 'files':files,'draft_inputs_relative_to_lane_root':src}
(b/'MANIFEST.json').write_bytes((json.dumps(obj,indent=2)+'\n').encode())
print(len(files),len(src),record(b/'MANIFEST.json'))
