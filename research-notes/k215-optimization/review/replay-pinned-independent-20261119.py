"""Bounded root replay for an already read, exact pinned independent reviewer."""
from pathlib import Path
from datetime import datetime,timezone
import ast,argparse,hashlib,json,time,threading,os
ROOT=Path(__file__).resolve().parent.parent
ap=argparse.ArgumentParser();ap.add_argument('script');ap.add_argument('pin');ap.add_argument('expected_status');ap.add_argument('receipt');a=ap.parse_args()
start=time.monotonic();timer=threading.Timer(24,lambda:os._exit(124));timer.daemon=True;timer.start()
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
p=(ROOT/a.script).resolve();assert p.is_relative_to(ROOT/'lanes/integration') and sha(p)==a.pin
body=[];removed=0
for st in ast.parse(p.read_text()).body:
 if isinstance(st,ast.Try):break
 if isinstance(st,ast.Assert)and ast.unparse(st.test)=='not OUT.exists()':removed+=1;continue
 body.append(st)
assert removed==1
ns={'__file__':str(p)};exec(compile(ast.Module(body=body,type_ignores=[]),str(p),'exec'),ns)
ns['run']();r=ns['report'];assert r['status']==a.expected_status
result={'status':'ROOT_PINNED_REVIEW_REPLAY_PASS','utc':datetime.now(timezone.utc).isoformat(),'reviewer_path':a.script,'reviewer_sha256':a.pin,'runner_sha256':sha(Path(__file__)),'method':'Read exact independent reviewer and dependencies; execute source and proof checks, omitting only existing-receipt assertion and receipt-writing suffix. No producer import or receipt inference premise.','result':r,'aggregate_seconds':time.monotonic()-start}
assert result['aggregate_seconds']<24
out=ROOT/'review'/a.receipt;assert out.parent.resolve()==(ROOT/'review').resolve()and out.suffix=='.json'
raw=(json.dumps(result,indent=2)+'\n').encode();assert len(raw)<3*1048576
with out.open('xb')as f:f.write(raw)
timer.cancel()
print(json.dumps({'receipt':str(out),'sha256':sha(out),'status':r['status'],'seconds':result['aggregate_seconds']},indent=2))
