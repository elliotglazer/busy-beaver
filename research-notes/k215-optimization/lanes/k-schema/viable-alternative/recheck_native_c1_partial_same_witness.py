"""Read-only exact replay of the partial C1 shared-witness assembly."""
from pathlib import Path
import hashlib,json
H=Path(__file__).resolve().parent;p=H/'build_native_c1_partial_canonical_same_witness_linked.py'
assert hashlib.sha256(p.read_bytes()).hexdigest()=='2dce4f4bef57ac35740e05a8811e8926b9fd60d8f1432200aadc109d119d7800'
d={'__file__':str(p)};exec(compile(p.read_text().split("raw=(json.dumps(link,")[0],str(p),'exec'),d)
p=H/'native-c1-partial-canonical-same-witness-linked-certificate.json';raw=p.read_bytes();assert hashlib.sha256(raw).hexdigest()=='7469e9f8642fec4f0ffbef9eec5d306eb18c22f73e5b283ddab354ac1af3d4df'
c=json.loads(raw);assert c==d['link'];d['check'](c)
print(json.dumps({'status':'PASS_READ_ONLY_PARTIAL_C1_SAME_WITNESS','rows':len(c['proof']),'negative_controls':len(d['negative']),'seconds':d['time'].monotonic()-d['START']}))
