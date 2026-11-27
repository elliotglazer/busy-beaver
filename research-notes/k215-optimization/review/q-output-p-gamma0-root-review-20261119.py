"""Root replay of independently read output clause audit."""
from pathlib import Path
import hashlib,json
W=Path(__file__).resolve().parents[1]
P=W/'lanes/integration/q-output-p-gamma0-independent-review/audit_common.py'
assert hashlib.sha256(P.read_bytes()).hexdigest()=='bd61370f3bbbba2e2a0854665a4a3fac2f025fd4e96aafbc1ec3055c0a5d70f5'
g={'__file__':str(P)}
exec(compile(P.read_text(),str(P),'exec'),g)
g['audit'](0,Path(__file__))
r=json.loads(Path(__file__).with_suffix('.json').read_bytes())
assert r['status']=='INDEPENDENT_OUTPUT_GAMMA0_SOURCE_NATIVE_CONSUMPTION_PASS'
