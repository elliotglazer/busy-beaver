"""Read-only standalone reproduction from a fresh manifest-bound temporary copy."""
from pathlib import Path
import argparse,hashlib,json,os,shutil,subprocess,sys,tempfile
ROOT=Path(__file__).resolve().parent
ap=argparse.ArgumentParser()
ap.add_argument('--verify-only',action='store_true')
ap.add_argument('--full',action='store_true')
ap.add_argument('--node',default=shutil.which('node') or 'node')
args=ap.parse_args()
m=json.loads((ROOT/'MANIFEST.json').read_text(encoding='utf-8'))
def verify(where):
 for rel,e in m['files'].items():
  p=where/rel
  if not p.is_file() or hashlib.sha256(p.read_bytes()).hexdigest()!=e['sha256']:
   raise SystemExit('Manifest mismatch: '+rel)
verify(ROOT)
print('PASS manifest:',len(m['files']),'files',flush=True)
if args.verify_only:raise SystemExit(0)
commands=[
 [sys.executable,'q218-review-20261127/check_q_builder_independent.py'],
 [args.node,'q218-review-20261127/check_q_table_independent.mjs'],
 [args.node,'q218-review-20261127/check_ram_semantics_independent.mjs'],
 [args.node,'q218-review-20261127/check_ram_cleanup_independent.mjs'],
 [sys.executable,'q218-review-20261127/check_ordinary_q_input_verifier.py'],
 [sys.executable,'q218-interface-20261127/check_segmented_phase_circuit.py'],
 [sys.executable,'q218-interface-20261127/bind_production_q_diagram.py']]
if args.full:commands += [[args.node,'q218-baseline-20261127/check_q_verifier_lowering.mjs'],[args.node,'q218-interface-20261127/replay_production_q_cycles.mjs']]
env=dict(os.environ,PYTHONDONTWRITEBYTECODE='1',PYTHONUTF8='1')
with tempfile.TemporaryDirectory(prefix='q105611-reproduce-') as temp:
 dest=Path(temp)
 for rel in m['files']:
  p=dest/rel;p.parent.mkdir(parents=True,exist_ok=True);shutil.copy2(ROOT/rel,p)
 for cmd in commands:
  print('\nRUN',' '.join(cmd),flush=True)
  subprocess.run(cmd,cwd=dest,env=env,check=True)
 verify(dest)
 print('\nPASS all reproduction checks; frozen inputs unchanged',flush=True)
