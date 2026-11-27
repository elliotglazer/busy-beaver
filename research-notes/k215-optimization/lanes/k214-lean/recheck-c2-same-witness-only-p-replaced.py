"""Read-only replay of the saved partial C2 P-field replacement."""
from pathlib import Path
import hashlib,json
own=Path(__file__).resolve().parent
g=own/'build-c2-same-witness-only-p-replaced.py'
assert hashlib.sha256(g.read_bytes()).hexdigest()=='a97f355693f05bd82ccd5849bb0eab13faba77cd37433315a1fb530bce1dfaa7'
s=g.read_text();stop="certpath=OWN/";assert s.count(stop)==1
e={'__file__':str(g)};exec(compile(s.split(stop)[0],str(g),'exec'),e)
p=own/'native-c2-same-witness-only-p-replaced-linked-certificate.json';b=p.read_bytes()
assert hashlib.sha256(b).hexdigest()=='a93a96398a7a1af2427e3f12821b8ba9b42c0b1b97452c96ea30ced5857f9090'
assert b==e['raw'];e['check'](json.loads(b))
print(json.dumps({'status':'SAVED_PARTIAL_C2_P_REPLAY_PASS','sha256':hashlib.sha256(b).hexdigest(),'rows':len(e['rows']),'terms':len(e['T']),'negative_controls':len(e['negative']),'seconds':e['time'].monotonic()-e['TOTALSTART']}))
