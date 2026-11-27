from pathlib import Path
import json,hashlib,sys
HERE=Path(__file__).resolve().parent
sys.path.insert(0,r'C:/Users/glaze/Documents/Codex/2026-11-12/k215-optimization/lanes/formula-encoding/pa196-backend')
import baseline as e
f=HERE/'pure-donor-head-196-0.native.tm'
f.write_bytes(f.read_bytes().replace(b'\r\n',b'\n'))
r=json.loads((HERE/'pure-donor-heads-receipt.json').read_text())
assert hashlib.sha256(f.read_bytes()).hexdigest()==r['best'][0]['native_sha256']
T={}
for line in f.read_text().splitlines():
    q,b,w,d,z=line.split();T[int(q),int(b)]=(int(w),1 if d=='R' else -1,int(z))
assert T==e.T
r['identity_table_exactly_original_rows']=True
(HERE/'pure-donor-heads-receipt.json').write_text(json.dumps(r,indent=2)+'\n')
r=json.loads((HERE/'pure-donor-order-receipt.json').read_text())
r.update(status='NO_SUPPORTED_LITERAL_TABLE',best_physical_states=None)
(HERE/'pure-donor-order-receipt.json').write_text(json.dumps(r,indent=2)+'\n')
names=['SK-PA-CALCULUS.md','sk-pa-receipt.json','PURE-DONOR-RESULTS.md','pure_donor_heads.py','pure_donor_order.py','pure_donor_rotations.py','pure-donor-heads-receipt.json','pure-donor-order-receipt.json','pure-donor-rotations-receipt.json']
out={'status':'PA191_OPEN_MEASURED_NEGATIVE_DONOR_RESULTS','target':191,'smallest_retained':196,
     'new_literal_improvement':False,'sk_comparison':'proof outline pending type-erasure coherence or annotated syntax',
     'donor_search_attempts':46656+90720+10590,'new_concrete_obstacle':'CC3 lacks a relocatable pure donor entry',
     'hashes':{n:hashlib.sha256((HERE/n).read_bytes()).hexdigest()for n in names}}
(HERE/'sk-donor-round-receipt.json').write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps(out))
