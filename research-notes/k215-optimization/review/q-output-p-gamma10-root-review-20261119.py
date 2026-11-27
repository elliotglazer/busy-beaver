"""Root replay after reading the complete independent output Gamma10 checker."""
from pathlib import Path
import hashlib,json
W=Path(__file__).resolve().parents[1]
SOURCE=W/'lanes/integration/q-output-p-gamma10-independent-review/review.py'
assert hashlib.sha256(SOURCE.read_bytes()).hexdigest()=='fca33001f257dd7c68f8bf022342497091ccfbdcd6d0352388f62730476219f8'
s=SOURCE.read_text();a="OUT=HERE/'review.json'";assert s.count(a)==1
s=s.replace(a,"OUT=W/'review/q-output-p-gamma10-root-review-20261119.json'")
exec(compile(s,str(SOURCE),'exec'),{'__file__':str(SOURCE)})
r=json.loads((W/'review/q-output-p-gamma10-root-review-20261119.json').read_bytes())
assert r['status']=='INDEPENDENT_OUTPUT_P_GAMMA10_SOURCE_NATIVE_AND_CONSUMPTION_PASS',r
