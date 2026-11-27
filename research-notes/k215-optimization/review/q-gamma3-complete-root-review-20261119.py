from pathlib import Path
import hashlib,json
W=Path(r'C:\Users\glaze\Documents\Codex\2026-11-12\k215-optimization')
S=W/'lanes/integration/q-gamma3-independent-review/review_gamma3.py'
O=W/'review/q-gamma3-complete-root-review-20261119.json'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
assert sha(S)=='9862e6ca866361fd30b23399895b2741bea3638777046c290a7cbe4a8c364b2e'
assert sha(S.with_suffix('.json'))=='afe1ce2949c94d0dc18890233e8eaf0e1e61b322fa7027b9dcd2f4b0477e3715'
src=S.read_text(); old='OUT=SELF.with_suffix(\'.json\')'; assert src.count(old)==1
src=src.replace(old,"OUT=W/'review/q-gamma3-complete-root-review-20261119.json'")
g={'__file__':str(S)}
exec(compile(src,str(S),'exec'),g)
r=json.loads(O.read_text())
assert r['reachable_linked_rows']==r['linked_rows']==193
assert len(r['parent_inputs'])==9 and len(r['negative_controls'])==18
print(json.dumps({'root_replay_sha256':sha(O),'root_runner_sha256':sha(Path(__file__))}))