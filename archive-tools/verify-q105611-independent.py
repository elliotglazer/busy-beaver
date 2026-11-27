from pathlib import Path
import argparse,hashlib,json,shutil,subprocess,tempfile,time,sys
REPO=Path(__file__).resolve().parents[1]
ap=argparse.ArgumentParser()
ap.add_argument('--source-root',default=str(REPO/'machines/q105611'))
ap.add_argument('--node',default=shutil.which('node'))
ap.add_argument('--work-root',default=None)
a=ap.parse_args();ROOT=Path(a.source_root).resolve()
DEP=Path(r'C:\Program Files\WindowsApps\OpenAI.CodexPrimaryRuntime.v26-1123-915-0_26.1123.915.0_x64__3k8sg7r9htsxt\dependencies')
PY=sys.executable; NODE=a.node or str(DEP/'node/bin/node.exe')
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
review=ROOT/'q218-review-20261127/Q105611-REVIEW-SNAPSHOT.json'
assert sha(review)=='48de11d874429a0c53dbe99ef8f8b9fe88e95cbef674c6b35e9a13ed3e8eb83b'
source=ROOT/'SOURCE-MANIFEST.json'
inputs=dict(json.loads(source.read_text(encoding='utf-8'))['files'])
for row in json.loads(review.read_text(encoding='utf-8'))['entries']:
 inputs[row['file']]={k:row[k] for k in ['bytes','sha256']}
for name in ['segmented-raw-donor.json','segmented-raw-donor-three.json','check_segmented_phase_circuit.py','segmented_circuit_history.py','segmented_phase_circuit.py']:
 p=ROOT/'q218-interface-20261127'/name
 inputs[p.relative_to(ROOT).as_posix()]={'bytes':p.stat().st_size,'sha256':sha(p)}
work=Path(tempfile.mkdtemp(prefix='q105611-root-replay-',dir=a.work_root))
for rel,pin in inputs.items():
 src=ROOT/rel;dst=work/rel
 assert src.stat().st_size==pin['bytes'] and sha(src)==pin['sha256'],rel
 assert dst.resolve().is_relative_to(work)
 dst.parent.mkdir(parents=True,exist_ok=True);shutil.copy2(src,dst)
commands=[(PY,'q218-review-20261127/check_q_builder_independent.py'),(NODE,'q218-review-20261127/check_ram_semantics_independent.mjs'),(NODE,'q218-review-20261127/check_ram_cleanup_independent.mjs'),(NODE,'q218-review-20261127/check_q_table_independent.mjs'),(PY,'q218-interface-20261127/check_segmented_phase_circuit.py')]
out=REPO/'evidence/q105611-independent-reproduction.json'
report={'kind':'fresh isolated independent Q source/table and generic circuit reproduction','work':str(work),'review_snapshot_sha256':sha(review),'inputs':inputs,'checks':[],'complete':False}
for exe,script in commands:
 t=time.monotonic();p=subprocess.run([exe,script],cwd=work,capture_output=True,text=True)
 row={'script':script,'exit_code':p.returncode,'seconds':time.monotonic()-t,'stdout':p.stdout,'stderr':p.stderr};report['checks'].append(row)
 out.write_text(json.dumps(report,indent=2)+'\n',encoding='utf-8')
 print(json.dumps({'script':script,'exit_code':p.returncode,'seconds':round(row['seconds'],3)}),flush=True)
 assert p.returncode==0,row
for rel,pin in inputs.items():assert sha(work/rel)==pin['sha256'],('mutated',rel)
report['all_input_files_unchanged']=True;report['complete']=True
out.write_text(json.dumps(report,indent=2)+'\n',encoding='utf-8')
print(json.dumps({'complete':True,'inputs':len(inputs),'checks':len(report['checks'])}),flush=True)
