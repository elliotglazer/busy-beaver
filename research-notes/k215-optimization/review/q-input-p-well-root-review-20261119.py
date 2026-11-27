from pathlib import Path
import hashlib,json,contextlib,io,time
W=Path('C:\\Users\\glaze\\Documents\\Codex\\2026-11-12\\k215-optimization')
S=W/'lanes/integration/q-input-p-well-independent-review/review.py'
O=W/'review/q-input-p-well-root-review-20261119.json'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
assert sha(S)=='7d5064bd947117e3d4017ead0b63ced432cd91a1b9220bb94111c5837c1f733b'
assert sha(S.with_name('review.json'))=='fe62d3f4795472956f515b446121556df87872042f643225def903b615cec00c'
src=S.read_text();old="OUT=HERE/'review.json'";assert src.count(old)==1
src=src.replace(old,"OUT=W/"+'review/q-input-p-well-root-review-20261119.json'.__repr__())
tick=time.monotonic()
with contextlib.redirect_stdout(io.StringIO()):exec(compile(src,str(S),'exec'),{'__file__':str(S)})
r=json.loads(O.read_text());assert r['status'].startswith('INDEPENDENT_')
assert r['reachable_root_rows']==r['root_rows']==9252
assert time.monotonic()-tick<25
print(json.dumps({'leaf':'well','status':r['status'],'rows':r['root_rows'],'seconds':r.get('elapsed_seconds',r.get('seconds')),'root_receipt_sha256':sha(O),'root_runner_sha256':sha(Path(__file__))}))
