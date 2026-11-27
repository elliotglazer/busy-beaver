"""Bind all post-freeze proof audit sources and actual certificates. The two dependency roots are siblings."""
from pathlib import Path
import json,hashlib
here=Path(__file__).resolve().parent
def item(p):return {'bytes':p.stat().st_size,'sha256':hashlib.sha256(p.read_bytes()).hexdigest()}
files={p.relative_to(here).as_posix():item(p) for p in sorted(here.rglob('*')) if p.is_file() and p.name!='MANIFEST.json' and '__pycache__'not in p.parts}
base=here.parent/'pra243';dependencies={k:item(base/k)for k in ('MANIFEST.json','equation_checker.py','protocol-a-candidate/pra243.tex')}
result={'scope':'PRA243 supplemental authored adversarial audit, literal mask and exact eleven-schema proof certificates',
 'frozen_candidate_dependencies':dependencies,'files':files}
out=here/'MANIFEST.json';out.write_bytes((json.dumps(result,indent=2)+'\n').encode());print(len(files),item(out))
