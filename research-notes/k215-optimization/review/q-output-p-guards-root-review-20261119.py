"""Root replay of the source-read, independently authored finite proof checker."""
from pathlib import Path
import hashlib,json
W=Path(__file__).resolve().parents[1]
SOURCE=W/'lanes/integration/q-output-p-guards-independent-review/review_output_p_guards_v2.py'
assert hashlib.sha256(SOURCE.read_bytes()).hexdigest()=='777b539ed76066bd8b711689d9870b7ef3069852300bdd61eaf187f27fc5cc63'
text=SOURCE.read_text(encoding='utf-8-sig')
assert text.count("OUT=HERE/'independent-review.json'")==1
text=text.replace("OUT=HERE/'independent-review.json'","OUT=W/'review/q-output-p-guards-root-review-20261119.json'")
exec(compile(text,str(SOURCE),'exec'),{'__file__':str(SOURCE)})
d=json.loads((W/'review/q-output-p-guards-root-review-20261119.json').read_bytes())
assert d['status']=='INDEPENDENT_OUTPUT_P_WELL_SUBSET_SOURCE_NATIVE_PASS',d
