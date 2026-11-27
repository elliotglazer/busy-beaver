from pathlib import Path
import hashlib,json,contextlib,io,time
W=Path('C:\\Users\\glaze\\Documents\\Codex\\2026-11-12\\k215-optimization')
S=W/'lanes/integration/q-input-p-subset-independent-review/review_subset.py'
O=W/'review/q-input-p-subset-root-review-20261119.json'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
assert sha(S)=='9f65a3ab2eb3baa5326a06f87f151a412eada0b5980458c0e0a0c86032ef4e16'
assert sha(S.with_name('review_subset.json'))=='4e90171828e03c2b3ae3282dada0e3dd0e54e305e0a0a5d7a0a83fcc43b450cc'
src=S.read_text();old="OUT=SELF.with_suffix('.json')";assert src.count(old)==1
src=src.replace(old,"OUT=W/"+'review/q-input-p-subset-root-review-20261119.json'.__repr__())
tick=time.monotonic()
with contextlib.redirect_stdout(io.StringIO()):exec(compile(src,str(S),'exec'),{'__file__':str(S)})
r=json.loads(O.read_text());assert r['status'].startswith('INDEPENDENT_')
assert r['reachable_root_rows']==r['root_rows']==16225
assert time.monotonic()-tick<25
print(json.dumps({'leaf':'subset','status':r['status'],'rows':r['root_rows'],'seconds':r.get('elapsed_seconds',r.get('seconds')),'root_receipt_sha256':sha(O),'root_runner_sha256':sha(Path(__file__))}))
