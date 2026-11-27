from pathlib import Path
import subprocess,json,time,hashlib
HERE=Path(__file__).resolve().parent;WS=HERE/'pa196';PIN='407cdc356f6b586635e71ac92be394255f4bfea4';start=time.monotonic()
def run(args):
 p=subprocess.run(args,check=True,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT);print(p.stdout[-2000:],flush=True);return p.stdout.strip()
assert not WS.exists(),'Do not replace an existing workspace'
run(['git','init',str(WS)])
run(['git','-C',str(WS),'remote','add','origin','https://github.com/jamesyc/BusyBeaver.git'])
run(['git','-C',str(WS),'fetch','--depth=1','origin',PIN])
run(['git','-C',str(WS),'checkout','--detach','FETCH_HEAD'])
head=run(['git','-C',str(WS),'rev-parse','HEAD']);assert head==PIN
r={'source_pin':head,'workspace':str(WS),'seconds':time.monotonic()-start,'source_only':True,'lean_toolchain':(WS/'lean-toolchain').read_text().strip(),'manifest_sha256':hashlib.sha256((WS/'lake-manifest.json').read_bytes()).hexdigest()}
(HERE/'checkout-receipt.json').write_text(json.dumps(r,indent=2)+'\n');print(json.dumps(r),flush=True)
