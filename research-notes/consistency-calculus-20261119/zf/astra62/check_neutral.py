from pathlib import Path
import json,hashlib
root=Path(__file__).resolve().parent
data=json.loads((root/'neutral-boot-rotations.json').read_text())
ref=json.loads((root/'ax-implicit-mp-receipt.json').read_text())
for r in data['trials']:
    if 'stem' not in r:continue
    stem=r['stem']; meta=dict(ref,sha256=r['table_sha256'])
    rows=json.loads((root/(stem+'.sites.json')).read_text())
    meta['source_sha256']=hashlib.sha256((root/(stem+'.sites.json')).read_bytes()).hexdigest()
    meta['source_instructions']=len(rows);(root/(stem+'-receipt.json')).write_text(json.dumps(meta,indent=2))
    print(stem,rows[25][0])
    rt=(root/'implicit_physical.py').read_text(encoding='utf-8-sig').replace("stem='ax-implicit-mp'",f"stem='{stem}'")
    exec(rt,{'__file__':str(root/'implicit_physical.py')})

