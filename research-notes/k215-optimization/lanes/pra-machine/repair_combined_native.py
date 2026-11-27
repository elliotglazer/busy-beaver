from pathlib import Path
import json,hashlib
P=Path(__file__).parent/'pa-combined-native-allocated'
raw=(P/'candidate.native.tm').read_bytes();old=b'301 1 0 L 16\n';new=b'301 1 0 L 10\n';assert raw.count(old)==1
newraw=raw.replace(old,new);(P/'repaired.native.tm').write_bytes(newraw)
(P/'repair.json').write_text(json.dumps({'row':[301,1],'old':[0,'L',16],'new':[0,'L',10],'reason':'Same CC2 suffix10101 entry repair already checked in PRA322. Full candidate runtime must pass again.','input_sha256':hashlib.sha256(raw).hexdigest(),'output_sha256':hashlib.sha256(newraw).hexdigest()},indent=2)+'\n')

