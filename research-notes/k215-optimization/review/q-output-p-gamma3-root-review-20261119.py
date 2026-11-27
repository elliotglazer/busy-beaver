"""Root replay after reading the complete independent output Gamma3 checker."""
from pathlib import Path
import hashlib,json
W=Path(__file__).resolve().parents[1]
SOURCE=W/'lanes/integration/q-output-p-gamma3-independent-review/review.py'
assert hashlib.sha256(SOURCE.read_bytes()).hexdigest()=='fe3ec2fd660e3d20f507feaad9267383e896df0d76279820a55d73bb20517433'
s=SOURCE.read_text();a="OUT=HERE/'review.json'";assert s.count(a)==1
s=s.replace(a,"OUT=W/'review/q-output-p-gamma3-root-review-20261119.json'")
exec(compile(s,str(SOURCE),'exec'),{'__file__':str(SOURCE)})
r=json.loads((W/'review/q-output-p-gamma3-root-review-20261119.json').read_bytes())
assert r['status']=='INDEPENDENT_OUTPUT_P_GAMMA3_SOURCE_NATIVE_AND_CONSUMPTION_PASS',r
