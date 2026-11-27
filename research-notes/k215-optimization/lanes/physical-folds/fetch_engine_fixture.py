import urllib.request,json,hashlib
from pathlib import Path
base='https://raw.githubusercontent.com/VladimirReshetnikov/ProveIt/c9dc79323429112c698100f3226a6e4d56c8b782/Computability/BusyBeaver/Research/ZFC/candidate-k215/'
paths=['alternatives/conditional-marker/research/source-packing/vendor/frozen_engine_rows219.json','alternatives/rho6/research/independent-encoding/allocation/inputs/frozen_engine_rows219.json']
bs=[urllib.request.urlopen(base+p).read() for p in paths]
assert bs[0]==bs[1]
p=Path(__file__).with_name('frozen_engine_rows219.json');p.write_bytes(bs[0]);d=json.loads(bs[0]);print('HASH',hashlib.sha256(bs[0]).hexdigest());print('keys',list(d));print('row_count',len(d['rows']));print('rows',d['rows']);print('metadata',json.dumps({k:v for k,v in d.items() if k!='rows'})[:4500])
r={'public_paths':paths,'sha256':hashlib.sha256(bs[0]).hexdigest(),'size':len(bs[0]),'copies_identical':True,'rows':len(d['rows'])}
p.with_name('engine-fixture-recovery.json').write_text(json.dumps(r,indent=2)+'\n')
