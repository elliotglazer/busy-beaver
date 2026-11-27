"""Read-only full recheck of the saved partial C2 witness link."""
from pathlib import Path
import hashlib
H=Path(__file__).resolve().parent
producer=H/'build_native_c2_partial_canonical_witness_linked.py'
assert hashlib.sha256(producer.read_bytes()).hexdigest()=='5d994b7e4970613ba84b6547461947753cf7a0076f2c55e183c2d1afc84f60e0'
code=producer.read_text().split("out=H/'native-c2-partial-canonical-witness-linked-certificate.json'")[0]
env={'__file__':str(producer)};exec(compile(code,str(producer),'exec'),env)
saved=(H/'native-c2-partial-canonical-witness-linked-certificate.json').read_bytes()
assert saved==env['raw'] and hashlib.sha256(saved).hexdigest()=='83f204507cddef975bdc29966c4c77776fbd7f82186f61e460a1d753c1249097'
print('Saved exact partial-witness link and all native parent replays PASS; '+str(len(env['negative']))+' negative controls reject.')
