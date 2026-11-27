from pathlib import Path
import hashlib,json
W=Path(r"C:\Users\glaze\Documents\Codex\2026-11-12\k215-optimization")
S=W/'lanes/integration/q-gamma7-independent-review/review.py'
O=W/'review/q-gamma7-complete-root-review-20261119.json'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
assert sha(S)=='b4a6f8be6b34fae401f220852c5c4d2ed11c3432ff728d44f3cf04c500c6fc02'
assert sha(S.with_suffix('.json'))=='106fd3ca951be612032f3dd52e1c36480df9152001e99a2c8f5476d8356f5396'
src=S.read_text();old="p=Path(__file__).with_name('review.json')";assert src.count(old)==1
src=src.replace(old,"p=W/'review/q-gamma7-complete-root-review-20261119.json'")
g={'__file__':str(S)};exec(compile(src,str(S),'exec'),g)
r=json.loads(O.read_text())
assert r['reachable_linked_rows']==r['linked_rows']==145
assert len(r['native_parent_inputs'])==7 and len(r['source_negative_controls'])+len(r['native_and_linked_negative_controls'])==19
print(json.dumps({'root_replay_sha256':sha(O),'root_runner_sha256':sha(Path(__file__))}))
