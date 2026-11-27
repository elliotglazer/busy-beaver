"""Read-only pin verification; does not execute imported sources or proofs."""
import hashlib,json,pathlib,time
started=time.process_time()
lane=pathlib.Path(__file__).resolve().parent
root=next(p for p in lane.parents if (p/'AGENTS.md').is_file() and (p/'review').is_dir())
manifest=json.loads((lane/'source-pins-v1.json').read_text(encoding='utf-8'))
seen=set()
for row in manifest['sources']:
    target=(root/row['path']).resolve()
    assert target.is_relative_to(root)
    assert row['path'] not in seen
    seen.add(row['path'])
    data=target.read_bytes()
    assert len(data)==row['bytes'] and len(data)<3*1024*1024,row['path']
    assert hashlib.sha256(data).hexdigest()==row['sha256'],row['path']
assert manifest['new_kernel_theorems']==0
print(json.dumps(dict(pass_=True,source_pins=len(seen),process_seconds=time.process_time()-started,writes=0,proof_or_machine_runs=0,builds=0,remote_actions=0),sort_keys=True))
