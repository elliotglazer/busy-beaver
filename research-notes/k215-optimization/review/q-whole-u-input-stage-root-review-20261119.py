"""Root replay of the independently audited input-side U stage."""
from pathlib import Path
import hashlib,json
W=Path(__file__).resolve().parents[1]
SOURCE=W/'lanes/integration/q-whole-u-input-stage-independent-review/review.py'
assert hashlib.sha256(SOURCE.read_bytes()).hexdigest()=='1bf5faad1c6b55755119f1f038aa588bcd9f61b9d2f6be8c08ed51931335a332'
s=SOURCE.read_text();a="OUT=HERE/'review.json'";assert s.count(a)==1
s=s.replace(a,"OUT=W/'review/q-whole-u-input-stage-root-review-20261119.json'")
exec(compile(s,str(SOURCE),'exec'),{'__file__':str(SOURCE)})
r=json.loads((W/'review/q-whole-u-input-stage-root-review-20261119.json').read_bytes())
assert r['status']=='INDEPENDENT_WHOLE_U_INPUT_STAGE_SOURCE_NATIVE_CONSUMPTION_PASS',r
