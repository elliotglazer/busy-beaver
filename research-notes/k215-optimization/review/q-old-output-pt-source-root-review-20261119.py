"""Root source-only replay after full reading; no native proof claim."""
from pathlib import Path
import hashlib,json
W=Path(__file__).resolve().parents[1]
SOURCE=W/'lanes/integration/q-old-output-pt-source-review/review_source_v2.py'
assert hashlib.sha256(SOURCE.read_bytes()).hexdigest()=='9d15f4b84a42a033834fb01e20d41af8c19727c4ac7b36486938ae5b71845a1c'
s=SOURCE.read_text();a="fp=HERE/'required-formulas.json';fp.open('xb').write(raw)";assert s.count(a)==1
s=s.replace(a,"fp=HERE/'required-formulas.json';assert fp.read_bytes()==raw")
a="(HERE/'source-review.json')";assert s.count(a)==2
s=s.replace(a,"(W/'review/q-old-output-pt-source-root-review-20261119.json')")
exec(compile(s,str(SOURCE),'exec'),{'__file__':str(SOURCE)})
r=json.loads((W/'review/q-old-output-pt-source-root-review-20261119.json').read_bytes())
assert r['status']=='INDEPENDENT_OLD_OUTPUT_PT_SOURCE_REVIEW_PASS',r
