"""Root replay after full base reading and both independently generated change reviews."""
from pathlib import Path
import hashlib,json
W=Path(__file__).resolve().parents[1]
SOURCE=W/'lanes/integration/q-specialized-u-to-canonical-independent-review/review-v2.py'
assert hashlib.sha256(SOURCE.read_bytes()).hexdigest()=='5e8684a9a5dde0137e3b8930175823be08a248c24d1796a424cca85f1c971263'
s=SOURCE.read_text();a="OUT=HERE/'review-v2.json'";assert s.count(a)==1
s=s.replace(a,"OUT=W/'review/q-specialized-u-to-canonical-root-review-20261119.json'")
exec(compile(s,str(SOURCE),'exec'),{'__file__':str(SOURCE)})
r=json.loads((W/'review/q-specialized-u-to-canonical-root-review-20261119.json').read_bytes())
assert r['status']=='INDEPENDENT_MODULAR_SPECIALIZED_U_TO_CANONICAL_PASS',r
