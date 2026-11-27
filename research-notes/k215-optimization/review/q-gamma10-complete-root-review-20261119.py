from pathlib import Path
import hashlib,json
W=Path(r"C:\Users\glaze\Documents\Codex\2026-11-12\k215-optimization")
S=W/'lanes/integration/q-gamma10-independent-review/review_gamma10.py'
O=W/'review/q-gamma10-complete-root-review-20261119.json'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
assert sha(S)=='d6b46461ce41886daa097435556c25cf75e10f7ea992b7e5062f5798e08ca360'
assert sha(S.with_name('independent-review.json'))=='4b583f77c973afe80749d2b161bb97c394d200c3a539d31f9f55c7a60f59a30c'
src=S.read_text();old="OUT=HERE/'independent-review.json'";assert src.count(old)==1
src=src.replace(old,"OUT=W/'review/q-gamma10-complete-root-review-20261119.json'")
g={'__file__':str(S)};exec(compile(src,str(S),'exec'),g)
r=json.loads(O.read_text())
assert r['reachable_linked_rows']==r['linked_rows']==315
assert len(r['parents'])==15 and len(r['negative_controls'])==19
print(json.dumps({'root_replay_sha256':sha(O),'root_runner_sha256':sha(Path(__file__))}))
