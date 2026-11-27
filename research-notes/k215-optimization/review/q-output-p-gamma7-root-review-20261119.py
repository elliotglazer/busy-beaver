"""Root replay of independently read output clause audit."""
from pathlib import Path
import hashlib,json
W=Path(__file__).resolve().parents[1]
P=W/'lanes/integration/q-output-p-gamma6-independent-review/audit_common.py'
assert hashlib.sha256(P.read_bytes()).hexdigest()=='dddab4bc0929201f0b56cd804ef6edbd0fdffe16c5cd44f9b040a17a60f96aa1'
g={'__file__':str(P)}
exec(compile(P.read_text(),str(P),'exec'),g)
g['audit'](7,Path(__file__))
r=json.loads(Path(__file__).with_suffix('.json').read_bytes())
assert r['status']=='INDEPENDENT_OUTPUT_GAMMA7_SOURCE_NATIVE_CONSUMPTION_PASS'
