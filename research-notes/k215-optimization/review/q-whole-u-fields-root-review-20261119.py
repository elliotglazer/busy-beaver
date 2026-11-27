"""Root replay after full reading of independent non-P U field audit."""
from pathlib import Path
import hashlib,json
W=Path(__file__).resolve().parents[1]
SOURCE=W/'lanes/integration/q-whole-u-fields-independent-review/review_fields.py'
assert hashlib.sha256(SOURCE.read_bytes()).hexdigest()=='7d4b200b70a7bc33c1478106ed9026a150965a7f926f2ddf321ef1e76ae2ef6b'
s=SOURCE.read_text();a="out=HERE/'independent-review.json'";assert s.count(a)==1
s=s.replace(a,"out=W/'review/q-whole-u-fields-root-review-20261119.json'")
exec(compile(s,str(SOURCE),'exec'),{'__file__':str(SOURCE)})
r=json.loads((W/'review/q-whole-u-fields-root-review-20261119.json').read_bytes())
assert r['status']=='INDEPENDENT_WHOLE_U_NON_P_FIELDS_SOURCE_NATIVE_PASS',r
