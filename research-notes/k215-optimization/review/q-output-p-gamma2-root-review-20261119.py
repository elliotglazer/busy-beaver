"""Root replay after reading the complete independent output Gamma2 checker."""
from pathlib import Path
import hashlib,json
W=Path(__file__).resolve().parents[1]
SOURCE=W/'lanes/integration/q-output-p-gamma2-independent-review/review.py'
assert hashlib.sha256(SOURCE.read_bytes()).hexdigest()=='5523b85decb39c677b8aa4d1de5410f572cd096445a4e47492d489b61c681dad'
s=SOURCE.read_text();a="OUT=HERE/'review.json'";assert s.count(a)==1
s=s.replace(a,"OUT=W/'review/q-output-p-gamma2-root-review-20261119.json'")
exec(compile(s,str(SOURCE),'exec'),{'__file__':str(SOURCE)})
r=json.loads((W/'review/q-output-p-gamma2-root-review-20261119.json').read_bytes())
assert r['status']=='INDEPENDENT_OUTPUT_P_GAMMA2_SOURCE_NATIVE_AND_CONSUMPTION_PASS',r
