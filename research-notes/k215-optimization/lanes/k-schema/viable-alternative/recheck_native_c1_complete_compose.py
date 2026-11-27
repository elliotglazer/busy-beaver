"""Read-only full finite-parent replay for exact C1 Compose linked proof."""
from pathlib import Path
import hashlib,json
H=Path(__file__).resolve().parent;p=H/'build_native_c1_complete_compose_linked.py'
assert hashlib.sha256(p.read_bytes()).hexdigest()=='03f6dc222378ca3016aaa4f12f2df28472f9858b9db6925e5d24cfcdcb0576b3'
d={'__file__':str(p)};exec(compile(p.read_text().split("raw=(json.dumps(link,")[0],str(p),'exec'),d)
p=H/'native-c1-complete-compose-linked-certificate.json';raw=p.read_bytes();assert hashlib.sha256(raw).hexdigest()=='7a6fdcbb65b28f71b0a7fef1c72fafb37e5701f6bb9a6a725504ef31b674d784'
c=json.loads(raw);assert c==d['link'];d['check'](c)
print(json.dumps({'status':'PASS_READ_ONLY_EXACT_COMPOSE','rows':len(c['proof']),'negative_controls':len(d['negative']),'seconds':d['time'].monotonic()-d['START']}))
