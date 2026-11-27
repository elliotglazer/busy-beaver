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
 note(phase,command=[str(x)for x in args]);job=k.CreateJobObjectW(None,None);limits=Extended();limits.BasicLimitInformation.LimitFlags=0x2300;limits.ProcessMemoryLimit=16*2**30;limits.JobMemoryLimit=96*2**30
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

import base64
PROBE_B64='bW9kdWxlCnB1YmxpYyBpbXBvcnQgUEExOTYuUGh5c2ljYWxFbmRwb2ludAoKLy0hIFRyYW5zaWVudCByZWFkLW9ubHkgYXVkaXQgb2YgdGhlIHNoYXJlZCwgcGlubmVkIHJ1bnRpbWUuCk5vIG5ldyBkZWZpbml0aW9ucyBvciBwcm9vZiB0YXJnZXRzLiBEZWxldGUgYWZ0ZXIgcm9vdCByZWNvcmRzIHRoZSBleGFjdCBvdXRwdXQuIC0vCiNwcmludCBheGlvbXMgTTYuWmlwLnJ1bl9hZGQKI3ByaW50IGF4aW9tcyBNNi5aaXAuelIKI3ByaW50IGF4aW9tcyBNNi5aaXAubm90X2hhbHRzX29mX3Bvc2l0aXZlX2ludmFyaWFudAojcHJpbnQgYXhpb21zIE02LlJ1bnRpbWUuZXhlY19zb3VuZAojcHJpbnQgYXhpb21zIE02LlJ1bnRpbWUuc01hdGNoZXNfY29uYwojcHJpbnQgYXhpb21zIFBBMTk2LlJ1bnRpbWVDb250cmFjdHMuc291bmQKI3ByaW50IGF4aW9tcyBQQTE5Ni5SdW50aW1lQ29udHJhY3RzLmhhbHRfc291bmQKI3ByaW50IGF4aW9tcyBQQTE5Ni5GcmFtZS5yb290RnJhbWVfZWZmZWN0CiNwcmludCBheGlvbXMgTTYuU291cmNlLnJlYWRGaWxlX2luY3IKI3ByaW50IGF4aW9tcyBNNi5Tb3VyY2UucmVhZEZpbGVfZGVjcgojcHJpbnQgYXhpb21zIE02LlNvdXJjZS5yZWFkRmlsZV9pbmNyZW1lbnRfd2l0aF9zcGFyZQojcHJpbnQgYXhpb21zIE02LlNvdXJjZS5jeWNsZV9wcmVmaXhfaGFsdGluZ19pZmYKI3ByaW50IGF4aW9tcyBQQTE5Ni5QcmltaXRpdmVTaW11bGF0aW9uLmltcGxlbWVudHNfaW5jCiNwcmludCBheGlvbXMgUEExOTYuUHJpbWl0aXZlU2ltdWxhdGlvbi5pbXBsZW1lbnRzX2RlYwojcHJpbnQgYXhpb21zIFBBMTk2LlByaW1pdGl2ZVNpbXVsYXRpb24uaW1wbGVtZW50c19oYWx0CiNwcmludCBheGlvbXMgUEExOTYuQ29tcGlsZXJDb3JyZWN0bmVzcy5zb3VyY2Vfbm9uaGFsdF90b19waHlzaWNhbAojcHJpbnQgYXhpb21zIFBBMTk2LkNvdmVyYWdlLmNvbXBsZXRlCiNwcmludCBheGlvbXMgUEExOTYuU3RhcnR1cC5zdGFydHVwX2V4YWN0CiNwcmludCBheGlvbXMgUEExOTYuUGh5c2ljYWxFbmRwb2ludC5ibGFua19ub25oYWx0aW5nX29mX3NvdXJjZQojcHJpbnQgYXhpb21zIFBBMTk2LlBoeXNpY2FsRW5kcG9pbnQuc291cmNlX2hhbHRfdG9fcGh5c2ljYWwKI3ByaW50IGF4aW9tcyBQQTE5Ni5QaHlzaWNhbEVuZHBvaW50LmJsYW5rX2hhbHRpbmdfaWZmX3NvdXJjZQo='
PROBE_HASH='7b550e29e10031ee222265e3a96161e87a8a7c38d8f3f1aad4f1defce01f623e'

OUT=Path('C:/K215Proof/Champions20261113');OUT.mkdir(exist_ok=True)
STATE=OUT/'runtime-audit-state.json';LOG=OUT/'runtime-audit.log';PROBES=OUT/'probes';PROBES.mkdir(exist_ok=True)
manifest=hashlib.sha256((WS/'lake-manifest.json').read_bytes()).hexdigest()
assert manifest=='598ef51f792023cf8d71f32b174ecfdf4317e79bcb27ea423f454de66264cf3c',manifest
actual=subprocess.check_output([str(GIT),'rev-parse','HEAD'],cwd=WS,text=True,timeout=30).strip();assert actual==PIN,actual
assert shutil.disk_usage(ROOT).free>4*2**30
source=base64.b64decode(PROBE_B64);assert hashlib.sha256(source).hexdigest()==PROBE_HASH
path=PROBES/'RuntimeAxiomProbe.lean';assert not path.exists();path.write_bytes(source)
env['PATH']=str(TOOL/'bin')+';'+str(GIT.parent)+';'+env.get('PATH','')
query='import os,json;print(json.dumps({k:os.environ[k] for k in ["LEAN_PATH","LEAN_SYSROOT"] if k in os.environ}))'
extra=json.loads(subprocess.check_output([str(TOOL/'bin/lake.exe'),'env',os.sys.executable,'-c',query],cwd=WS,env=env,text=True,timeout=120));env.update(extra)
env['LEAN_PATH']=str(PROBES)+';'+env.get('LEAN_PATH','')
stamp=time.monotonic();record={'probe_sha256':PROBE_HASH,'upstream':actual,'manifest_sha256':manifest,'free_bytes':shutil.disk_usage(ROOT).free}
try:
 run([TOOL/'bin/lean.exe','-j1','-M4096',path],'RUNTIME_AXIOM_AUDIT',cwd=PROBES,timeout=300);record['pass']=True
except Exception as ex:record.update({'pass':False,'error':repr(ex)})
record['seconds']=time.monotonic()-stamp;record['log']=LOG.read_text(encoding='utf-8',errors='replace') if LOG.exists() else ''
(OUT/'runtime-audit-result.json').write_text(json.dumps(record,indent=2)+'\n');print('RUNTIME_AUDIT_RESULT='+json.dumps(record),flush=True)
