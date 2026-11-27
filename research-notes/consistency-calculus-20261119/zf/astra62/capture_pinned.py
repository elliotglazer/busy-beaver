from pathlib import Path
import json,hashlib
from collections import defaultdict,Counter
root=Path(__file__).resolve().parent;old=root.parent
stem='pinned207';table=(old/'baseline/data/zf207.tm').read_bytes();sites=(old/'zf-source-sites.json').read_bytes()
(root/(stem+'.tm')).write_bytes(table);(root/(stem+'.sites.json')).write_bytes(sites)
labels=[q for q in range(210) if q not in [126,178]];names={q:i for i,q in enumerate(labels)}
meta=dict(states=207,decoder_entry=names[74],native_to_dense=names,source_sha256=hashlib.sha256(sites).hexdigest(),sha256=hashlib.sha256(table).hexdigest(),source_instructions=4341)
(root/(stem+'-receipt.json')).write_text(json.dumps(meta,indent=2))
capture=(root/'capture_engine.py').read_text(encoding='utf-8-sig')
patch="""top=top.replace('ax-implicit-mp','pinned207')
start=top.index('baseNames=');end=top.index('def parse_table')
top=top[:start]+'''names={int(k):v for k,v in meta['native_to_dense'].items()}
lit=(old/'baseline/ProofSources/M207/Literal.lean').read_text()
inverse=json.loads(re.search(r'def inverseTable : List Nat := (\\\\[[^\\\\n]+\\\\])',lit)[1])
labels=[q for q in range(210) if q not in (126,178)]
dense2native={v:inverse[labels.index(k)] for k,v in names.items()}
'''+top[end:]
exec(top,ns)"""
capture=capture.replace('exec(top,ns)',patch).replace('warm-engine-windows.json','pinned207-engine-windows.json')
exec(capture,{'__file__':str(root/'capture_engine.py')})

