from pathlib import Path
import json,base64,hashlib
H=Path(__file__).resolve().parent
roots=json.loads((H/'readiness.json').read_text())['weak_theory']['external']
files={'remote_bootstrap.py':(H/'remote_bootstrap.py').read_bytes(),'cache-roots.json':json.dumps(roots).encode(),'install_curl.py':(H/'install_curl.py').read_bytes()}
ps=['$ErrorActionPreference="Stop"','New-Item -ItemType Directory -Force -Path "C:/K215Proof/BB196" | Out-Null']
for n,data in files.items():
 ps.append('[IO.File]::WriteAllBytes("C:/K215Proof/BB196/'+n+'",[Convert]::FromBase64String("'+base64.b64encode(data).decode()+'"))')
 ps.append('if((Get-FileHash -LiteralPath "C:/K215Proof/BB196/'+n+'" -Algorithm SHA256).Hash.ToLower() -ne "'+hashlib.sha256(data).hexdigest()+'"){throw "Transfer hash mismatch"}')
ps+=['& C:/K215Proof/tools/python314/python.exe C:/K215Proof/BB196/install_curl.py','if($LASTEXITCODE -ne 0){throw "curl install failed"}','& C:/K215Proof/tools/python314/python.exe C:/K215Proof/BB196/remote_bootstrap.py','if($LASTEXITCODE -ne 0){throw "bootstrap failed; inspect retained log"}']
payload={'DocumentName':'AWS-RunPowerShellScript','InstanceIds':['i-0d554310f02f6be10'],'Comment':'BB196 exact Lean435 and weak-theory dependencies only','Parameters':{'commands':ps,'executionTimeout':['14400']},'TimeoutSeconds':180}
p=H/'ssm-bootstrap-v4.json';p.write_text(json.dumps(payload,indent=2)+'\n');print(p);print(p.stat().st_size);print(hashlib.sha256(p.read_bytes()).hexdigest())
