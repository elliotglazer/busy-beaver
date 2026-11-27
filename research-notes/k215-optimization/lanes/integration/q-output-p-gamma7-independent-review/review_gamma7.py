from pathlib import Path
import hashlib
w=Path(__file__).resolve().parents[3];p=w/'lanes/integration/q-output-p-gamma6-independent-review/audit_common.py'
assert hashlib.sha256(p.read_bytes()).hexdigest()=='dddab4bc0929201f0b56cd804ef6edbd0fdffe16c5cd44f9b040a17a60f96aa1'
g={'__file__':str(p)};exec(compile(p.read_text(encoding='utf-8-sig'),str(p),'exec'),g)
g['audit'](7,Path(__file__))
