from pathlib import Path
import hashlib,json
W=Path(r"C:\Users\glaze\Documents\Codex\2026-11-12\k215-optimization")
S=W/'lanes/integration/q-gamma9-independent-review/review_gamma9_v2.py'
O=W/'review/q-gamma9-complete-root-review-20261119.json'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
assert sha(S)=='3b3ef73ebf8fe619e53bc2c5b239a70493aaeee4865f05394dfb226c4fd5ae53'
assert sha(S.with_name('independent-review.json'))=='07f9d538add963b2dabb916efdce6b8ec03194f0d0d7b31e9bb02f08f2432d64'
src=S.read_text();old="OUT=HERE/'independent-review.json'";assert src.count(old)==1
src=src.replace(old,"OUT=W/'review/q-gamma9-complete-root-review-20261119.json'")
g={'__file__':str(S)};exec(compile(src,str(S),'exec'),g)
r=json.loads(O.read_text())
assert r['reachable_linked_rows']==r['linked_rows']==315
assert len(r['parents'])==15 and len(r['negative_controls'])==14
print(json.dumps({'root_replay_sha256':sha(O),'root_runner_sha256':sha(Path(__file__))}))
