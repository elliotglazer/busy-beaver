"""Root replay after reading the independent modular U composition checker."""
from pathlib import Path
import hashlib,json
W=Path(__file__).resolve().parents[1]
SOURCE=W/'lanes/integration/q-whole-u-composition-independent-review/review-v2.py'
assert hashlib.sha256(SOURCE.read_bytes()).hexdigest()=='a0c2af67d49ac5ad934ab40d592360ddc6dc3614f9b783c73c4d7547aece476b'
s=SOURCE.read_text();a="OUT=HERE/'review-v2.json'";assert s.count(a)==1
s=s.replace(a,"OUT=W/'review/q-whole-u-composition-root-review-20261119.json'")
exec(compile(s,str(SOURCE),'exec'),{'__file__':str(SOURCE)})
r=json.loads((W/'review/q-whole-u-composition-root-review-20261119.json').read_bytes())
assert r['status']=='INDEPENDENT_MODULAR_WHOLE_U_COMPOSITION_PASS',r
