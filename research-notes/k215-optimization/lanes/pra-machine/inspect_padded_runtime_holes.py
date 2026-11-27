from pathlib import Path
import json
from blank_initializer import read_table
P=Path(__file__).parent
K=read_table(P/'pa-padded-native-allocated3/repaired.native.tm');R=json.loads((P/'pa-padded-native-allocated3/repaired-runtime64.json').read_text());B=json.loads((P.parent/'formula-encoding/pa196-backend/native-box-protected-rows.json').read_text())
protected={tuple(x)for x in R['coverage']['read_rows']}|{(x['q'],x['read'])for x in B['rows']}
print(sorted(set(K)-protected))
