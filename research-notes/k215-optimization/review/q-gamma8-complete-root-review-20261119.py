from pathlib import Path
import hashlib,json
W=Path(r"C:\Users\glaze\Documents\Codex\2026-11-12\k215-optimization")
S=W/'lanes/integration/q-gamma8-independent-review/review_gamma8_v2.py'
O=W/'review/q-gamma8-complete-root-review-20261119.json'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
assert sha(S)=='66bd6552bedbc8eaec0c5ffc96df4a05267e009bddf2531c4ed77585df1417bd'
assert sha(S.with_name('independent-review.json'))=='8aff6b62f7d1de4ada50b6add2103fcb5b2ccb6d77e2bc9252f6875d27c56a8d'
src=S.read_text();old="OUT=HERE/'independent-review.json'";assert src.count(old)==1
src=src.replace(old,"OUT=W/'review/q-gamma8-complete-root-review-20261119.json'")
g={'__file__':str(S)};exec(compile(src,str(S),'exec'),g)
r=json.loads(O.read_text())
assert r['reachable_linked_rows']==r['linked_rows']==315
assert len(r['parents'])==15 and len(r['negative_controls'])==14
print(json.dumps({'root_replay_sha256':sha(O),'root_runner_sha256':sha(Path(__file__))}))
