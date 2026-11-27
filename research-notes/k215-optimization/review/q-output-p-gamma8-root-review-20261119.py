"""Root replay after reading the complete independent output Gamma8 checker."""
from pathlib import Path
import hashlib,json
W=Path(__file__).resolve().parents[1]
SOURCE=W/'lanes/integration/q-output-p-gamma8-independent-review/review.py'
assert hashlib.sha256(SOURCE.read_bytes()).hexdigest()=='442a19a0673b1fc68769cdc5b5fd1e51fcac8ae18437ae03ee973b234b001b74'
s=SOURCE.read_text();a="OUT=HERE/'review.json'";assert s.count(a)==1
s=s.replace(a,"OUT=W/'review/q-output-p-gamma8-root-review-20261119.json'")
exec(compile(s,str(SOURCE),'exec'),{'__file__':str(SOURCE)})
r=json.loads((W/'review/q-output-p-gamma8-root-review-20261119.json').read_bytes())
assert r['status']=='INDEPENDENT_OUTPUT_P_GAMMA8_SOURCE_NATIVE_AND_CONSUMPTION_PASS',r
