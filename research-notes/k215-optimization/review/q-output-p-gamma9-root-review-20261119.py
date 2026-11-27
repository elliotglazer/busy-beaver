"""Root replay after reading the complete independent output Gamma9 checker."""
from pathlib import Path
import hashlib,json
W=Path(__file__).resolve().parents[1]
SOURCE=W/'lanes/integration/q-output-p-gamma9-independent-review/review.py'
assert hashlib.sha256(SOURCE.read_bytes()).hexdigest()=='9e394f597668519830f210a3292f6e5a03928ac3f7ebb2d264041b75c3c17c27'
s=SOURCE.read_text();a="OUT=HERE/'review.json'";assert s.count(a)==1
s=s.replace(a,"OUT=W/'review/q-output-p-gamma9-root-review-20261119.json'")
exec(compile(s,str(SOURCE),'exec'),{'__file__':str(SOURCE)})
r=json.loads((W/'review/q-output-p-gamma9-root-review-20261119.json').read_bytes())
assert r['status']=='INDEPENDENT_OUTPUT_P_GAMMA9_SOURCE_NATIVE_AND_CONSUMPTION_PASS',r
