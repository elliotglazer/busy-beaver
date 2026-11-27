"""Read-only bounded replay of saved canonical C1 input/witness link."""
from pathlib import Path
import hashlib,json
H=Path(__file__).resolve().parent
p=H/'build_native_c1_canonical_premise_supplied_witness.py'
assert hashlib.sha256(p.read_bytes()).hexdigest()=='d69266348fee575c3d6918b98bd21c309e6c8370b936e7c03717197834f80d49'
d={'__file__':str(p)}
exec(compile(p.read_text().split("raw=(json.dumps(link,")[0],str(p),'exec'),d)
p=H/'native-c1-canonical-premise-supplied-witness-linked-certificate.json'
raw=p.read_bytes();assert hashlib.sha256(raw).hexdigest()=='e1801ba8836bf9c4e1f3d7f0795af203ce8faed4c8deb40710e95db0cdda42f5'
c=json.loads(raw);assert c==d['link'];d['check'](c)
print(json.dumps({'status':'PASS_READ_ONLY','rows':len(c['proof']),'terms':len(c['terms']),'negative_controls':len(d['neg']),'seconds':d['time'].monotonic()-d['START']}))
