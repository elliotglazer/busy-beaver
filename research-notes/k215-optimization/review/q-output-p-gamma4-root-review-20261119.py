"""Root replay after reading the complete independent output Gamma4 checker."""
from pathlib import Path
import hashlib,json
W=Path(__file__).resolve().parents[1]
SOURCE=W/'lanes/integration/q-output-p-gamma4-independent-review/review.py'
assert hashlib.sha256(SOURCE.read_bytes()).hexdigest()=='6fa916bda061d3745c876f62c27d88a370f851150193affb92009fb87e153f40'
s=SOURCE.read_text();a="OUT=HERE/'review.json'";assert s.count(a)==1
s=s.replace(a,"OUT=W/'review/q-output-p-gamma4-root-review-20261119.json'")
exec(compile(s,str(SOURCE),'exec'),{'__file__':str(SOURCE)})
r=json.loads((W/'review/q-output-p-gamma4-root-review-20261119.json').read_bytes())
assert r['status']=='INDEPENDENT_OUTPUT_P_GAMMA4_SOURCE_NATIVE_AND_CONSUMPTION_PASS',r
