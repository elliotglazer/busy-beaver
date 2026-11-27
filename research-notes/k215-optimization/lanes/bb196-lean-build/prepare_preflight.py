from pathlib import Path
import json,base64
HERE=Path(__file__).resolve().parent
ps="$ErrorActionPreference='Stop'; Get-CimInstance Win32_OperatingSystem | Select-Object Caption,FreePhysicalMemory,TotalVisibleMemorySize; Get-PSDrive C | Select-Object Name,Used,Free; Get-Command git,python,lean,lake -ErrorAction SilentlyContinue | Select-Object Name,Source; Get-ChildItem C:\\Users -Directory | ForEach-Object { Get-ChildItem (Join-Path $_.FullName '.elan\\toolchains') -Directory -ErrorAction SilentlyContinue | Select-Object FullName }; Get-ChildItem C:\\K215Proof -Directory -ErrorAction SilentlyContinue | Select-Object Name; Get-Process lean,lake -ErrorAction SilentlyContinue | Select-Object Id,CPU,WorkingSet64"
payload={'DocumentName':'AWS-RunPowerShellScript','InstanceIds':['i-0d554310f02f6be10'],'Comment':'BB196 pinned Lean build readiness only','Parameters':{'commands':[ps],'executionTimeout':['120']},'TimeoutSeconds':180}
(HERE/'ssm-preflight.json').write_text(json.dumps(payload,indent=2)+'\n')
data=base64.b64encode(json.dumps(payload).encode()).decode();command="python3 -c 'import base64,pathlib;pathlib.Path(\"/tmp/bb196-preflight.json\").write_bytes(base64.b64decode(\""+data+"\"))' && aws ssm send-command --cli-input-json file:///tmp/bb196-preflight.json --query Command.CommandId --output text"
(HERE/'cloudshell-preflight-command.txt').write_text(command+'\n');print('Prepared preflight payload; no credentials included.')
