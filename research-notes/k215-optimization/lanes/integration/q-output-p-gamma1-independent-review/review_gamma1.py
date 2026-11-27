from pathlib import Path
import hashlib
w=Path(__file__).resolve().parents[3];p=w/'lanes/integration/q-output-p-gamma0-independent-review/audit_common.py';g={'__file__':str(p)}
exec(compile(p.read_text(encoding='utf-8-sig'),str(p),'exec'),g)
g['audit'](1,Path(__file__))
