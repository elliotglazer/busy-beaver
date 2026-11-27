from pathlib import Path
import hashlib
p=Path(__file__).with_name('audit_common.py');g={'__file__':str(p)}
exec(compile(p.read_text(encoding='utf-8-sig'),str(p),'exec'),g)
g['audit'](0,Path(__file__))
