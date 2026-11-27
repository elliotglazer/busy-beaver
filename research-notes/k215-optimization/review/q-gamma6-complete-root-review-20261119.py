from pathlib import Path
import hashlib,json
W=Path(r'C:\Users\glaze\Documents\Codex\2026-11-12\k215-optimization')
S=W/'lanes/integration/q-gamma6-independent-review/review_gamma6.py'
O=W/'review/q-gamma6-complete-root-review-20261119.json'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
assert sha(S)=='4c9d5dfd3cdd1c1bb1f845e2fc8d81a318da70926229bb3798d41ad9d3dd31a5'
assert sha(S.with_suffix('.json'))=='fea3d4dbaf4c316a20ba183c1d8ac1d3ea6eb97c6d04ced59a96a5f3df9e0c0c'
src=S.read_text(); old='OUT=SELF.with_suffix(\'.json\')'; assert src.count(old)==1
src=src.replace(old,"OUT=W/'review/q-gamma6-complete-root-review-20261119.json'")
g={'__file__':str(S)}
exec(compile(src,str(S),'exec'),g)
r=json.loads(O.read_text())
assert r['reachable_linked_rows']==r['linked_rows']==145
assert len(r['parent_inputs'])==7 and len(r['negative_controls'])==18
print(json.dumps({'root_replay_sha256':sha(O),'root_runner_sha256':sha(Path(__file__))}))