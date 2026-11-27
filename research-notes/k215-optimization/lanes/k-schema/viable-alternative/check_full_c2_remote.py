"""AWS entrypoint: replay exact C2 dependencies and its finite closed adapter.
Run once on the authorized remote worker, with an external 4GiB memory limit.
The pinned independent final reader may replace this producer-side consumer.
"""
from pathlib import Path
from datetime import datetime,timezone
import hashlib,json,sys,time,threading,os
H=Path(__file__).resolve().parent;W=H.parents[2];M=W/'lanes/logical-basis/bb195-metatheory';K=W/'lanes/k214-lean'
START=time.monotonic();phases=[]
def timeout():
 print(json.dumps({'status':'TIME_LIMIT_120_SECONDS','seconds':time.monotonic()-START}),flush=True);os._exit(124)
timer=threading.Timer(120,timeout);timer.daemon=True;timer.start()
def prefix(label,path,pin,marker,argv=None):
 raw=path.read_bytes();assert hashlib.sha256(raw).hexdigest()==pin;text=raw.decode('utf-8-sig');assert text.count(marker)==1
 oldargv=sys.argv[:];t=time.monotonic();env={'__file__':str(path)}
 try:
  if argv is not None:sys.argv=argv
  exec(compile(text.split(marker)[0],str(path),'exec'),env)
 finally:sys.argv=oldargv
 phases.append({'phase':label,'seconds':time.monotonic()-t,'reader_sha256':pin});print(json.dumps(phases[-1]),flush=True);return env
UP='2b7f0c3c760222d6590cca99f8284b8f69859f609d588a74e342407a16c094bf';UR='d1ce4a41a75d5d07be86098f4c15bc419d076332ebb258b06dfaec7dd0514b18'
u=prefix('whole_U',M/'check-whole-c2-u-forward-independent.py',UR,'\nnegative=[]',[str(M/'check-whole-c2-u-forward-independent.py'),UP,'lanes/q-machine/viable-alternative/whole-output-pt-independent-review.txt','6fd66954222e92d09e48a72cedd2e277894823a2dd64d90a9bf39c4de32c5bcc'])
p=prefix('whole_shallow_P',K/'check-shallow-whole-p-independent.py','76a754d51f09ccd89e0bbc7f8717020a57a14721a41867446894feeeb167a492','\nnegative=[]')
w=prefix('partial_same_witness',M/'check-c2-partial-canonical-witness-independent.py','97a7a9ad345820f4d07158064668b9e2c02c15508331a28ef6af4b5c466e893a','\nnegative=[]')
a=prefix('native_adapter',H/'build_full_c2_constant_adapter.py','a1c3c34e9e8737b119d8f7238ee8af84bf446ce1429d662aa632e6b359135f88','check(packet,checked);negative=[]')
CP='fb3c965e6c0a4be7024f5d95c846a89a5902eb3c39fdcb6fb2489a7d2c6cc57a';raw=(H/'native-full-c2-constant-linked-certificate.json').read_bytes();assert len(raw)<=3*1048576 and hashlib.sha256(raw).hexdigest()==CP;c=json.loads(raw)
# Each source formula is imported only after its actual finite proof replay.
assert u['out'][-1]==u['loc'](u['C'])[u['C']['output']]
assert p['whole'](p['C'])==p['canon'](p['C']['terms'])[p['C']['output']]
assert w['rows'][-1]==w['lm'][w['L']['output']]
closed={name:a['ci'](env[key],env[key]['output'])for name,env,key in[('U',u,'C'),('P',p,'C'),('WITNESS',w,'L')]}
assert closed==a['checked'];out=a['check'](c,closed)
assert out[-1]==a['I'](a['HH'],a['C2'])
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'FULL_C2_ACTUAL_FINITE_REPLAY_PASS_PENDING_DISTINCT_ASSEMBLY_REVIEW','certificate_sha256':CP,'entrypoint_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'source_sha256':a['SP'],'source_target':[284,13472],'same_witnesses':[22,23],'rows':len(out),'GEN_labels':[23,22,21,20,19],'phase_timings':phases,'seconds':time.monotonic()-START,'memory_limit_target_bytes':4*1024**3,'memory_limit_enforcement':'external_worker_job','scope':'Exact full C2 native finite proof, contingent only on completed actual dependency replay reported here. No full X0, cardinalD/J, kernel theorem or BB195 claim.'}
assert report['seconds']<120;timer.cancel()
with(H/'native-full-c2-constant-remote-check.json').open('x')as f:f.write(json.dumps(report,indent=2)+'\n')
print(json.dumps(report,indent=2),flush=True)
