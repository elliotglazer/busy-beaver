"""Root replay of the source-read, independently authored finite proof checker."""
from pathlib import Path
import hashlib,json
W=Path(__file__).resolve().parents[1]
SOURCE=W/'lanes/integration/q-input-p0-independent-review/review_complete_input_p.py'
assert hashlib.sha256(SOURCE.read_bytes()).hexdigest()=='cfd727503bbbb81c14af324e9e2b3166413c7835153baf52e3014d364ce5ea40'
text=SOURCE.read_text(encoding='utf-8-sig')
assert text.count("OUT=HERE/'complete-input-p-review.json'")==1
text=text.replace("OUT=HERE/'complete-input-p-review.json'","OUT=W/'review/q-input-p-complete-root-review-20261119.json'")
exec(compile(text,str(SOURCE),'exec'),{'__file__':str(SOURCE)})
d=json.loads((W/'review/q-input-p-complete-root-review-20261119.json').read_bytes())
assert d['status']=='INDEPENDENT_COMPLETE_INPUT_P_SOURCE_NATIVE_LINKED_AND_CONSUMPTION_PASS',d
