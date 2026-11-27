from pathlib import Path
import json,hashlib,re,subprocess,os,shutil,time
R=Path('C:/K215Proof/BB196');WS=R/'pa196';lean=R/'toolchains/lean-4.35.0-windows/bin/lean.exe';exe=R/'cache/curl-7.88.1';ca=R/'cache/curl-ca-bundle.crt';out=R/'transport-probe.ltar'
assert shutil.disk_usage(R).free>4*2**30
assert exe.is_file() and ca.is_file()
assert hashlib.sha256(ca.read_bytes()).hexdigest()=='427c064216761a1e72a8b30f0d954d08cb6e4435a82091fb865afd20c8497285'
assert hashlib.sha256(exe.read_bytes()).digest()==hashlib.sha256((R/'tools/curl-8.23.0_9-win64-mingw/bin/curl.exe').read_bytes()).digest()
configs=list((WS/'.cache').glob('curl-*.cfg'))+list((R/'cache').glob('curl-*.cfg'))
if not configs:
 log=(R/'bootstrap.log').read_text(encoding='utf-8',errors='replace');name=re.search(r'([0-9a-f]{16}\.ltar)\.\d+\.part',log).group(1);assert 'https://cache.mathlib.org/mathlib4-master' in log
 cfg=R/'transport-request-recovered.cfg';cfg.write_text('# Exact requested hash recovered from retained failed-transfer log; pinned Location.fileURL is root/f/hash.\n# bootstrap.log SHA256 '+hashlib.sha256((R/'bootstrap.log').read_bytes()).hexdigest()+'\nurl = https://cache.mathlib.org/mathlib4-master/f/'+name+'\n');configs=[cfg]
cfg=max(configs,key=lambda p:p.stat().st_mtime);urls=[s.split('=',1)[1].strip().strip(chr(34)) for s in cfg.read_text().splitlines() if s.startswith('url = ')];assert urls
url=urls[0];assert url.startswith('https://cache.mathlib.org/mathlib4-master/') and url.endswith('.ltar')
source='''import Lean
 def main : IO Unit := do
  let cmd := CMD
  IO.println s!"SELECTED_PATH {cmd}"
  let child ← IO.Process.spawn { cmd := cmd, args := #["--cacert", CA, "--location", "--connect-timeout", "10", "--max-time", "30", "--write-out", "%{json}", "--output", OUT, URL], stdin := .null, stdout := .piped, stderr := .piped }
  IO.println s!"CHILD_PID {child.pid}"
  let stdout ← IO.asTask child.stdout.readToEnd Task.Priority.dedicated
  let stderr ← child.stderr.readToEnd
  let code ← child.wait
  let stdout ← IO.ofExcept stdout.get
  IO.FS.writeFile "C:/K215Proof/BB196/transport-curl.json" stdout
  IO.println "CURL_JSON_SAVED"
  IO.eprintln stderr
  IO.println s!"EXIT_CODE {code}"
  if code != 0 then throw <| IO.userError "curl process failed"
  let bytes ← IO.FS.readBinFile OUT
  IO.println s!"FILE_BYTES {bytes.size}"
  if bytes.size == 0 then throw <| IO.userError "empty cache blob"
'''
for k,v in [('CMD',str(exe)),('CA',str(ca)),('OUT',str(out)),('URL',url)]:source=re.sub(r"\b"+k+r"\b",lambda m:json.dumps(v),source)
p=R/'TransportProbe.lean';p.write_text(source,encoding='utf-8');env=dict(os.environ);env['CURL_CA_BUNDLE']=str(ca)
start=time.monotonic();res=subprocess.run([str(lean),'-j1','-M2048','--run',str(p)],cwd=R,env=env,stdout=subprocess.PIPE,stderr=subprocess.PIPE,text=True,encoding='utf-8',timeout=90)
(R/'transport-probe.log').write_text(res.stdout,encoding='utf-8');record={'elapsed_seconds':time.monotonic()-start,'lean_exit':res.returncode,'selected_path':str(exe),'binary_sha256':hashlib.sha256(exe.read_bytes()).hexdigest(),'ca_sha256':hashlib.sha256(ca.read_bytes()).hexdigest(),'config':str(cfg),'config_sha256':hashlib.sha256(cfg.read_bytes()).hexdigest(),'url':url,'log':res.stdout}
try:
 report=json.loads((R/'transport-curl.json').read_text(encoding='utf-8'))
 record['curl']={k:report[k] for k in ['http_code','exitcode','ssl_verify_result','size_download','time_total','url_effective','curl_version']};record['raw_curl_json']='C:/K215Proof/BB196/transport-curl.json';record['stderr']=res.stderr;record['file_bytes']=out.stat().st_size;record['file_sha256']=hashlib.sha256(out.read_bytes()).hexdigest();record['pass']=res.returncode==0 and report['http_code']==200 and report['exitcode']==0 and record['file_bytes']>0
except Exception as ex:record['pass']=False;record['parse_error']=repr(ex)
(R/'transport-probe-result.json').write_text(json.dumps(record,indent=2)+'\n');print(json.dumps(record),flush=True)
assert record['pass'],'Transport test failed; do not restart full cache'
