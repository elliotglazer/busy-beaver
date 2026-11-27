"""Root replay of the independently audited output-side U stage."""
from pathlib import Path
import hashlib,json
W=Path(__file__).resolve().parents[1]
SOURCE=W/'lanes/integration/q-whole-u-output-stage-independent-review/review.py'
assert hashlib.sha256(SOURCE.read_bytes()).hexdigest()=='38fdef7ecf2b48107ed1095ec26c2408020bd2eb266e8d8dccb30578de6460ec'
s=SOURCE.read_text();a="OUT=HERE/'review.json'";assert s.count(a)==1
s=s.replace(a,"OUT=W/'review/q-whole-u-output-stage-root-review-20261119.json'")
exec(compile(s,str(SOURCE),'exec'),{'__file__':str(SOURCE)})
r=json.loads((W/'review/q-whole-u-output-stage-root-review-20261119.json').read_bytes())
assert r['status']=='INDEPENDENT_WHOLE_U_OUTPUT_STAGE_SOURCE_NATIVE_LINKED_CONSUMPTION_PASS',r
