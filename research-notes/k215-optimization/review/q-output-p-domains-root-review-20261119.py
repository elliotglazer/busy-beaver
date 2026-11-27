"""Root replay after reading the complete independent output-P domain checker."""
from pathlib import Path
import hashlib,json
W=Path(__file__).resolve().parents[1]
SOURCE=W/'lanes/integration/q-output-p-domains-independent-review/review.py'
assert hashlib.sha256(SOURCE.read_bytes()).hexdigest()=='93053330127ae35bd402b4b6b5330b53040d6daa9c459dd7608a0349ea01a0b1'
s=SOURCE.read_text();a="OUT=HERE/'review.json'";assert s.count(a)==1
s=s.replace(a,"OUT=W/'review/q-output-p-domains-root-review-20261119.json'")
exec(compile(s,str(SOURCE),'exec'),{'__file__':str(SOURCE)})
r=json.loads((W/'review/q-output-p-domains-root-review-20261119.json').read_bytes())
assert r['status']=='INDEPENDENT_OUTPUT_P_DOMAINS_SOURCE_NATIVE_CONSUMPTION_PASS',r
