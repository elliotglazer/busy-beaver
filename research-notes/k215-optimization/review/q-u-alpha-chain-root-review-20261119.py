"""Root replay after full reading of independent alpha-chain checker."""
from pathlib import Path
import hashlib,json
W=Path(__file__).resolve().parents[1]
SOURCE=W/'lanes/integration/q-u-alpha-chain-independent-review/review_alpha_chain.py'
assert hashlib.sha256(SOURCE.read_bytes()).hexdigest()=='48881064047b28cae41d1a26fafb3530881ace71b3b096ce7f2e2b135524db4c'
s=SOURCE.read_text();a="(H/'independent-review.json')";assert s.count(a)==1
s=s.replace(a,"(W/'review/q-u-alpha-chain-root-review-20261119.json')")
exec(compile(s,str(SOURCE),'exec'),{'__file__':str(SOURCE)})
r=json.loads((W/'review/q-u-alpha-chain-root-review-20261119.json').read_bytes())
assert r['status']=='INDEPENDENT_ALPHA_CHAIN_SOURCE_NATIVE_LINKED_PASS',r
