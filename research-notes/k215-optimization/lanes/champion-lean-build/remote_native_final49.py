from pathlib import Path
import ctypes,ctypes.wintypes as wt,hashlib,json,os,shutil,subprocess,time,urllib.request,zipfile
ROOT=Path('C:/K215Proof/BB196');ROOT.mkdir(exist_ok=True);LOG=ROOT/'bootstrap.log';STATE=ROOT/'bootstrap-state.json'
PIN='407cdc356f6b586635e71ac92be394255f4bfea4';TOOL=ROOT/'toolchains'/'lean-4.35.0-windows';WS=ROOT/'pa196';GIT=Path('C:/K215Proof/mingit/cmd/git.exe')
def note(phase,**kw):
 r={'utc':time.strftime('%Y-%m-%dT%H:%M:%SZ',time.gmtime()),'phase':phase,**kw};STATE.write_text(json.dumps(r,indent=2)+'\n');print(json.dumps(r),flush=True)
class Basic(ctypes.Structure):
 _fields_=[('PerProcessUserTimeLimit',ctypes.c_longlong),('PerJobUserTimeLimit',ctypes.c_longlong),('LimitFlags',wt.DWORD),('MinimumWorkingSetSize',ctypes.c_size_t),('MaximumWorkingSetSize',ctypes.c_size_t),('ActiveProcessLimit',wt.DWORD),('Affinity',ctypes.c_size_t),('PriorityClass',wt.DWORD),('SchedulingClass',wt.DWORD)]
class Counters(ctypes.Structure):_fields_=[(n,ctypes.c_ulonglong)for n in ['ReadOperationCount','WriteOperationCount','OtherOperationCount','ReadTransferCount','WriteTransferCount','OtherTransferCount']]
class Extended(ctypes.Structure):_fields_=[('BasicLimitInformation',Basic),('IoInfo',Counters),('ProcessMemoryLimit',ctypes.c_size_t),('JobMemoryLimit',ctypes.c_size_t),('PeakProcessMemoryUsed',ctypes.c_size_t),('PeakJobMemoryUsed',ctypes.c_size_t)]
k=ctypes.WinDLL('kernel32',use_last_error=True);k.CreateJobObjectW.restype=wt.HANDLE;k.CreateJobObjectW.argtypes=[ctypes.c_void_p,wt.LPCWSTR];k.SetInformationJobObject.argtypes=[wt.HANDLE,ctypes.c_int,ctypes.c_void_p,wt.DWORD];k.AssignProcessToJobObject.argtypes=[wt.HANDLE,wt.HANDLE];k.CloseHandle.argtypes=[wt.HANDLE]
env=dict(os.environ);env['MATHLIB_CACHE_DIR']=str(ROOT/'cache');env['CURL_CA_BUNDLE']=str(ROOT/'cache/curl-ca-bundle.crt');env.update({'GIT_CONFIG_COUNT':'1','GIT_CONFIG_KEY_0':'http.sslBackend','GIT_CONFIG_VALUE_0':'openssl'})
def run(args,phase,cwd=ROOT,timeout=3600):
 if shutil.disk_usage(ROOT).free<4*2**30:raise RuntimeError('Disk reserve below4GiB')
 note(phase,command=[str(x)for x in args]);job=k.CreateJobObjectW(None,None);limits=Extended();limits.BasicLimitInformation.LimitFlags=0x2300;limits.ProcessMemoryLimit=4*2**30;limits.JobMemoryLimit=4*2**30
 if not job or not k.SetInformationJobObject(job,9,ctypes.byref(limits),ctypes.sizeof(limits)):raise ctypes.WinError(ctypes.get_last_error())
 start=time.monotonic()
 try:
  with LOG.open('ab')as f:
   p=subprocess.Popen([str(x)for x in args],cwd=cwd,env=env,stdout=f,stderr=subprocess.STDOUT)
   if not k.AssignProcessToJobObject(job,wt.HANDLE(int(p._handle))):p.kill();raise ctypes.WinError(ctypes.get_last_error())
   while p.poll()is None:
    if time.monotonic()-start>timeout or shutil.disk_usage(ROOT).free<4*2**30:raise RuntimeError('Time or disk bound reached')
    time.sleep(2)
   if p.returncode:raise RuntimeError(phase+' exited '+str(p.returncode))
 finally:k.CloseHandle(job)
 note(phase+'_PASS',seconds=time.monotonic()-start,free_bytes=shutil.disk_usage(ROOT).free)

import base64,zlib,stat
OUT=Path('C:/K215Proof/Champions20261113/native-final49');OUT.mkdir(parents=True,exist_ok=True)
STATE=OUT/'state.json';LOG=OUT/'driver.log'
workspace=Path('C:/K215Proof/Champions20261113/native-final46/workspace')
raw=(workspace/'BUNDLE-MANIFEST.json').read_bytes();assert hashlib.sha256(raw).hexdigest()=='13b6a20fe6c19e34f84993207633553cc1ec5325c2041318c4f837f82340c0e9';manifest=json.loads(raw)
for item in manifest['files']:
 p=workspace/item['path'];assert p.resolve().is_relative_to(workspace.resolve());data=p.read_bytes();assert len(data)==item['bytes']and hashlib.sha256(data).hexdigest()==item['sha256']
archive=OUT/'delta.zip';assert hashlib.sha256(archive.read_bytes()).hexdigest()=='f3c86fcce06d3dd7c4eda897eac2313e88b6d0d4509234b7d286f7ba3d3b2890'
with zipfile.ZipFile(archive)as z:
 names=z.namelist();mp=[n for n in names if n.endswith('DELTA1-MANIFEST.json')];assert len(mp)==1
 raw=z.read(mp[0]);assert hashlib.sha256(raw).hexdigest()=='093eac44db1d1910d94917c6d91bc377c6236a602ef17cdc9447108dcae9730d';delta=json.loads(raw);expected={'workspace/'+x['path']:x for x in delta['files']};assert len(expected)==3 and set(names)==set(expected)|set(mp)
 for name,item in expected.items():
  dest=workspace/item['path'];assert dest.resolve().is_relative_to(workspace.resolve());info=z.getinfo(name);assert not stat.S_ISLNK(info.external_attr>>16);data=z.read(name);assert len(data)==item['bytes']and len(data)<3*2**20 and hashlib.sha256(data).hexdigest()==item['sha256']
  if dest.exists():assert dest.read_bytes()==data
  else:dest.parent.mkdir(parents=True,exist_ok=True);dest.write_bytes(data)
 (OUT/'delta-manifest.json').write_bytes(raw)
results=[]
for i,entry in enumerate(manifest['entrypoints']):
 src=workspace/entry['path'];assert hashlib.sha256(src.read_bytes()).hexdigest()==entry['sha256']
 report=workspace/entry['expected_output'];assert not report.exists()
 LOG=OUT/f'audit-{i}.log';assert not LOG.exists();rec={'entry':entry,'pass':False};start=time.monotonic()
 try:
  run([os.sys.executable,'-B',src,*entry['args']],f'AUDIT_{i}',cwd=workspace,timeout=120)
  rr=report.read_bytes();rec.update(pass_result=json.loads(rr),report_sha256=hashlib.sha256(rr).hexdigest(),report_bytes=len(rr));rec['pass']=True
 except Exception as exc:rec['error']=repr(exc)
 rec['seconds']=time.monotonic()-start;rec['log']=LOG.read_text(encoding='utf-8',errors='replace')if LOG.exists()else'';results.append(rec)
 (OUT/'results.json').write_text(json.dumps(results,indent=2)+'\n');print('AUDIT_STATUS',i,rec['pass'],rec['seconds'],flush=True)
bundle=json.dumps({'delta_sha256':'f3c86fcce06d3dd7c4eda897eac2313e88b6d0d4509234b7d286f7ba3d3b2890','archive_sha256':'2903d19be4e393e5a436677f1f18e78bdf9854ff2e815a8460547931bc0268ef','manifest_sha256':'13b6a20fe6c19e34f84993207633553cc1ec5325c2041318c4f837f82340c0e9','results':results}).encode();(OUT/'full-results.json').write_bytes(bundle)
print('RESULTS_B64='+base64.b64encode(zlib.compress(bundle,9)).decode(),flush=True);print('RAW_SHA256='+hashlib.sha256(bundle).hexdigest(),flush=True)
assert all(x['pass']for x in results),'Native final audits failed; full evidence retained'
