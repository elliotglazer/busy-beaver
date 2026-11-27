from pathlib import Path
import json
from pa_retention import examine,HERE
CP=HERE.parent/'formula-encoding'/'conditional-pointed';O=HERE/'conditional-pointed-search'
files=[CP/'pa-round2-0-0-h5swap-local-whole.json',CP/'pa-round2-0-0-h5swap-local-direct-drop.json',CP/'pa-round2-0-0-h5swap-pointed-narrow-00.json']+sorted(O.glob('*direct-rot-*.json'))[:5]
r=[examine(p)for p in files]
(O/'retention.json').write_text(json.dumps(r,indent=2)+'\n')
for x in r:print(json.dumps({k:v for k,v in x.items()if k not in ('forced_universal','incompatible_old')}),flush=True)
