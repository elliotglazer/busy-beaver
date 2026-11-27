"""Identity-preserving merge of the two App directions, explicit2MiB/25s limits."""
from pathlib import Path
from datetime import datetime,timezone
import copy,json,hashlib,time
H=Path(__file__).resolve().parent;start=time.monotonic()
def read(name,pin):
 raw=(H/name).read_bytes();assert hashlib.sha256(raw).hexdigest()==pin;return json.loads(raw)
L=read('native-fixed-app-to-hygienic-certificate.json','e284b2a06b302c5f57ce273529510f48df3678797102b4bbe14df183ee0434e7')
R=read('native-hygienic-app-to-fixed-certificate.json','d927daacbed1888f685628f5a018c06fa4cded189fc026d51a6fae260e397b22')
assert L['terms']==R['terms'] and L['definitions']==R['definitions'] and L['templates'][:97]==R['templates'][:97]
assert len(L['templates'])==len(R['templates'])==98
C={**L,'templates':L['templates']+[R['templates'][-1]],'roots':L['roots']+R['roots']}
reader=H/'review_native_empty_relation_steps.py';env={'__file__':str(reader)};exec(compile(reader.read_text().split('SUBPIN=')[0],str(reader),'exec'),env)
done,sizes,depths,counts=env['ns']['replay'](C);assert time.monotonic()-start<25
raw=(json.dumps(C,separators=(',',':'))+'\n').encode();assert len(raw)<2*1048576
out=H/'native-fixed-app-hygienic-certificate.json';assert not out.exists();out.write_bytes(raw)
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'COMBINED_NATIVE_REPLAY_PASS_PENDING_INDEPENDENT_REVIEW','certificate_sha256':hashlib.sha256(raw).hexdigest(),'bytes':len(raw),'size_cap':2*1048576,'time_cap_seconds':25,'seconds':time.monotonic()-start,'templates':len(C['templates']),'merge_source_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'roots':{n:{'rows':len(done[n]['proof']),'tree_nodes':sizes[n],'tree_depth':depths[n]} for n in C['roots']},'scope':'Same-free-label App alpha conversion only; no free-coordinate specialization or full P/U/X0 bridge.'}
out=H/'native-fixed-app-hygienic-combined-generation.json';assert not out.exists();out.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report,indent=2))
