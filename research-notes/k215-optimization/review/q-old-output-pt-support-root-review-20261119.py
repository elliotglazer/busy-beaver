"""Root replay after reading the full independent checker and v2 changes."""
from pathlib import Path
import hashlib,json
W=Path(__file__).resolve().parents[1]
SOURCE=W/'lanes/integration/q-old-output-pt-support-independent-review/review-v2.py'
assert hashlib.sha256(SOURCE.read_bytes()).hexdigest()=='e2d2279895b045a8d2117a22b23c0e8e5dc41f13ac30660024ad6d7c4d3b2c33'
s=SOURCE.read_text();a="(OUT/'review-v2.json')";assert s.count(a)==1
s=s.replace(a,"(W/'review/q-old-output-pt-support-root-review-20261119.json')")
exec(compile(s,str(SOURCE),'exec'),{'__file__':str(SOURCE)})
r=json.loads((W/'review/q-old-output-pt-support-root-review-20261119.json').read_bytes())
assert r['status']=='INDEPENDENT_OLD_OUTPUT_PT_SUPPORT_PASS',r
