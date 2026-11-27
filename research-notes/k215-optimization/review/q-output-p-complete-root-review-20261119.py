"""Root replay of the fully read independent output-P and P0 audit."""
from pathlib import Path
import hashlib,json
W=Path(__file__).resolve().parents[1]
SOURCE=W/'lanes/integration/q-output-p-complete-independent-review/review.py'
assert hashlib.sha256(SOURCE.read_bytes()).hexdigest()=='7ec39e26805f5fa7ecff6f6418409b68668d46a91245995d8923668e0609e496'
s=SOURCE.read_text();a="OUT=HERE/'review.json'";assert s.count(a)==1
s=s.replace(a,"OUT=W/'review/q-output-p-complete-root-review-20261119.json'")
exec(compile(s,str(SOURCE),'exec'),{'__file__':str(SOURCE)})
r=json.loads((W/'review/q-output-p-complete-root-review-20261119.json').read_bytes())
assert r['status']=='INDEPENDENT_COMPLETE_OUTPUT_P_SOURCE_NATIVE_LINKED_CONSUMPTION_PASS',r
