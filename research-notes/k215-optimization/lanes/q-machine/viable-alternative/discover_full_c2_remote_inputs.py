"""Dependency inventory only. Native proof replay is deliberately NOT performed."""
from pathlib import Path
from collections import Counter,defaultdict
from datetime import datetime,timezone
import builtins,hashlib,json,sys,time,types
OWN=Path(__file__).resolve().parent;W=OWN.parents[2];M=W/'lanes/logical-basis/bb195-metatheory'
START=time.monotonic();real_exec=builtins.exec;opened=set();write_manifest=False;stub_calls=0

def metadata_only(c):
 global stub_calls
 stub_calls+=1
 return {s['name']:s for s in c['templates']},defaultdict(int),defaultdict(int),Counter()
metadata_only._inventory_stub=True

def inventory_exec(code,globals_=None,locals_=None,**kwargs):
 if globals_ is None:
  frame=sys._getframe(1);globals_=frame.f_globals
  if locals_ is None:locals_=frame.f_locals
 if locals_ is None:locals_=globals_
 globals_['exec']=inventory_exec
 value=real_exec(code,globals_,locals_,**kwargs)
 for env in(globals_,locals_):
  for name in('replay','replay_alias'):
   if name in env and callable(env[name]):env[name]=metadata_only
  ns=env.get('ns')
  if isinstance(ns,dict):
   for name in('replay','replay_alias'):
    if name in ns and callable(ns[name]):ns[name]=metadata_only
 return value

def audit(event,args):
 if event!='open' or not isinstance(args[0],str):return
 p=Path(args[0]).resolve()
 try:p.relative_to(W)
 except ValueError:return
 mode=args[1]
 if isinstance(mode,str)and any(c in mode for c in'wxa'):
  assert write_manifest and p==OWN/'full-c2-shared-remote-input-manifest.json','Inventory does not permit proof-result writes'
 elif p.is_file():opened.add(p)
sys.addaudithook(audit)

seeds=[(OWN/'review_full_c2_remote.py','out=check(C);negative=[]'),(M/'check-whole-u-free27-application-independent.py','out=check(C)\nnegative=[]')]
results=[]
for path,marker in seeds:
 text=path.read_text(encoding='utf-8-sig');assert text.count(marker)==1
 env={'__file__':str(path),'exec':inventory_exec};sys.argv=[str(path),'--remote-full-replay']
 inventory_exec(compile(text.split(marker)[0],str(path),'exec'),env)
 # Checking this small adapter conditionally is inventory/diagnostic only.
 assert env['check'](env['C'])
 results.append({'reader':path.relative_to(W).as_posix(),'sha256':hashlib.sha256(path.read_bytes()).hexdigest(),'source_and_adapter_diagnostic':'conditional only; native leaves unchecked'})
 assert time.monotonic()-START<25
files=[]
for p in sorted(opened):
 raw=p.read_bytes();assert len(raw)<=3*1048576
 files.append({'path':p.relative_to(W).as_posix(),'sha256':hashlib.sha256(raw).hexdigest(),'bytes':len(raw)})
assert time.monotonic()-START<25
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'TRANSPORT_INVENTORY_ONLY_NO_PROOF_REPLAY','discovery_method':'Exact opened-file footprint of the unchanged positive reader paths with native replay deliberately stubbed to unchecked template metadata. All real native proof checking remains mandatory remotely. No producer generator executed.','entrypoints':results,'files':files,'file_count':len(files),'total_bytes':sum(x['bytes']for x in files),'native_metadata_stub_calls':stub_calls,'seconds':time.monotonic()-START,'inventory_script_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'remote_limits':{'seconds_per_final_reader':120,'memory_bytes':4*1024**3,'artifact_bytes':3*1048576},'expected_final_targets':['literal EC284 -> C2_13472','actual closed whole-U implication specialized freely22->27']}
write_manifest=True
with(OWN/'full-c2-shared-remote-input-manifest.json').open('x',encoding='utf-8')as f:json.dump(report,f,indent=2);f.write('\n')
print(json.dumps({k:v for k,v in report.items()if k!='files'},indent=2))
