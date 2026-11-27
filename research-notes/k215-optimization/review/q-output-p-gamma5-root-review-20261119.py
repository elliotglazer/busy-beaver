"""Root replay after reading the complete independent output Gamma5 checker."""
from pathlib import Path
import hashlib,json
W=Path(__file__).resolve().parents[1]
SOURCE=W/'lanes/integration/q-output-p-gamma5-independent-review/review.py'
assert hashlib.sha256(SOURCE.read_bytes()).hexdigest()=='063c0324e87a1a8d73c5b87cbaaf7919c2583ad7a380c8a5caf3e8abd4d8dcf6'
s=SOURCE.read_text();a="OUT=HERE/'review.json'";assert s.count(a)==1
s=s.replace(a,"OUT=W/'review/q-output-p-gamma5-root-review-20261119.json'")
exec(compile(s,str(SOURCE),'exec'),{'__file__':str(SOURCE)})
r=json.loads((W/'review/q-output-p-gamma5-root-review-20261119.json').read_bytes())
assert r['status']=='INDEPENDENT_OUTPUT_P_GAMMA5_SOURCE_NATIVE_AND_CONSUMPTION_PASS',r
