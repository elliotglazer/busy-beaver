from pathlib import Path
import json
from blank_initializer import read_table
P=Path(__file__).parent
K=read_table(P/'pa-cd2safe-allocated100/repaired.native.tm')
R=json.loads((P/'pra328-counter-start/runtime64.json').read_text())
B=json.loads((P.parent/'formula-encoding/pa196-backend/native-box-protected-rows.json').read_text())
protected={tuple(x)for x in R['coverage']['read_rows']}|{(x['q'],x['read'])for x in B['rows']}
free=set(K)-protected
print(json.dumps({'runtime_rows':len(K),'protected':len(set(K)&protected),'free':len(free),'free_rows':sorted(free),'free_by_symbol':{b:len([q for q,r in free if r==b])for b in(0,1)},'both_free':[q for q,b in free if b==0 and(q,1)in free]},indent=2))

