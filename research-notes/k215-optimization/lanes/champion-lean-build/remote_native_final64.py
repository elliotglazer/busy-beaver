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
OUT=Path('C:/K215Proof/Champions20261113/native-final64');OUT.mkdir(parents=True,exist_ok=True)
STATE=OUT/'state.json';LOG=OUT/'driver.log';workspace=OUT/'workspace';archive=OUT/'inputs.zip'
assert hashlib.sha256(archive.read_bytes()).hexdigest()=='51d9d18a77e75d834bf095160694532d1701a4492d66ab36f93d3bd71f5f789d'
with zipfile.ZipFile(archive)as z:
 raw=z.read('BUNDLE-MANIFEST.json');assert hashlib.sha256(raw).hexdigest()=='1c101ed02458fd009930aff1f313762fa6ea6f364d7e55971261e2fec6f246ad';manifest=json.loads(raw)
 expected={'workspace/'+p:item for p,item in manifest['files'].items()};assert len(expected)==13 and set(z.namelist())==set(expected)|{'BUNDLE-MANIFEST.json'}
 for name,item in expected.items():
  dest=OUT/name;assert dest.resolve().is_relative_to(workspace.resolve());info=z.getinfo(name);assert not stat.S_ISLNK(info.external_attr>>16);data=z.read(name);assert len(data)==item['bytes'] and len(data)<3*2**20 and hashlib.sha256(data).hexdigest()==item['sha256']
  if dest.exists():assert dest.read_bytes()==data
  else:dest.parent.mkdir(parents=True,exist_ok=True);dest.write_bytes(data)
 (OUT/'input-manifest.json').write_bytes(raw)
entry=workspace/manifest['entrypoint'];report=workspace/'lanes/k-schema/viable-alternative/native-c3-canonical-bij-input-linked-full-check.json';assert not report.exists();LOG=OUT/'audit.log';assert not LOG.exists();rec={'pass':False};start=time.monotonic()
try:
 run([os.sys.executable,'-B',entry,*manifest['arguments']],'FULL_C3_BIJ_INPUT',cwd=workspace,timeout=120)
 rr=report.read_bytes();r=json.loads(rr);assert r['status']=='FULL_FINITE_C3_BIJ_INPUT_REPLAY_PASS' and set(r['actual_native_replayed'])=={'range','total','injective','onto','adapter'} and r['certificate_sha256']=='267b024306e47db5502135372bd1c806657e519992e1294f20a7846477f993d5'
 rec.update({'pass':True,'report':r,'report_sha256':hashlib.sha256(rr).hexdigest(),'report_bytes':len(rr)})
except Exception as exc:rec['error']=repr(exc)
rec['seconds']=time.monotonic()-start;rec['log']=LOG.read_text(encoding='utf-8',errors='replace')if LOG.exists()else''
bundle=json.dumps({'archive_sha256':'51d9d18a77e75d834bf095160694532d1701a4492d66ab36f93d3bd71f5f789d','manifest_sha256':'1c101ed02458fd009930aff1f313762fa6ea6f364d7e55971261e2fec6f246ad','result':rec,'freeDiskBytes':shutil.disk_usage(ROOT).free}).encode();(OUT/'full-results.json').write_bytes(bundle)
print('RESULTS_B64='+base64.b64encode(zlib.compress(bundle,9)).decode(),flush=True);print('RAW_SHA256='+hashlib.sha256(bundle).hexdigest(),flush=True)
assert rec['pass'],'Full C3 Bij input check failed; evidence retained'
