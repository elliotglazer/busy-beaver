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

DATA={'Q218/SourceSite28.lean': 'bW9kdWxlCnB1YmxpYyBpbXBvcnQgUTIxOC5SdW50aW1lQ29udHJhY3RzCgovLSEKT25lIGV4YWN0IFEyMTggc291cmNlLXNpdGUgY29udHJhY3QuIEluIHRoZSBwaW5uZWQgc291cmNlLnNpdGVzLmpzb24sCm9yZGluYWwgMjggaXMgQ0k4IGF0IDEwMDAxMDEwIGFuZCBvcmRpbmFsIDI5IGlzIHRoZSBuZXh0IHNpdGUgYXQgMTAwMDEwMTEwLgpUaGUgc291cmNlLXRvLXBoeXNpY2FsIHJlZ2lzdGVyIG1hcHBpbmcgc2VuZHMgcmVnaXN0ZXIgOCB0byBjZWxsIDEuCgpUaGUgc3ltYm9saWMgY2hlY2sgYmVsb3cgaGFzIG5vIGNvbmNyZXRlIHJlZ2lzdGVyIHZhbHVlcyBvciBnYXAgYm91bmQuClRoZSBmdWxsIHNvdXJjZS1hcnJheS9vcmRpbmFsIGJpbmRpbmcgaXMgc3RpbGwgYSBzZXBhcmF0ZSBpbnRlZ3JhdGlvbiBzdGVwOwp0aGlzIG1vZHVsZSBmaXhlcyB0aGVzZSB0d28gbGl0ZXJhbCBwYXRocyBhbmQgdGhlIGV4YWN0IGluc3RydWN0aW9uIGVmZmVjdC4KLS8KCkBbZXhwb3NlXSBwdWJsaWMgc2VjdGlvbgpuYW1lc3BhY2UgUTIxOC5Tb3VyY2VTaXRlMjgKb3BlbiBNNi5aaXAgTTYuUnVudGltZSBNNi5Tb3VyY2UKCi8tLSBFeGFjdCBwYXRoIG9mIHNvdXJjZSBvcmRpbmFsIDI4LCB3aG9zZSBpbnN0cnVjdGlvbiBpcyBDSTguIC0vCmRlZiBzb3VyY2VQYXRoIDogTGlzdCBCb29sIDo9IFt0cnVlLCBmYWxzZSwgZmFsc2UsIGZhbHNlLCB0cnVlLCBmYWxzZSwgdHJ1ZSwgZmFsc2VdCgovLS0gRXhhY3QgcGF0aCBvZiB0aGUgZm9sbG93aW5nIHNvdXJjZSBvcmRpbmFsLCAyOS4gLS8KZGVmIHRhcmdldFBhdGggOiBMaXN0IEJvb2wgOj0gW3RydWUsIGZhbHNlLCBmYWxzZSwgZmFsc2UsIHRydWUsIGZhbHNlLCB0cnVlLCB0cnVlLCBmYWxzZV0KCi8tLSBJbmNyZW1lbnQgY2VsbCAxLCBrZWVwaW5nIHRoZSBjb21wbGV0ZSBmaWxlIGFuZCBhcHBlbmRpbmcgdGhlIHJ1bnRpbWUgc3BhcmUuIC0vCmRlZiBjb250cmFjdCA6IFEyMTguUnVudGltZUNvbnRyYWN0cy5Db250cmFjdCA6PQogIOKfqG5vbmUsIFEyMTguUnVudGltZUNvbnRyYWN0cy5yb290RnJhbWUgc291cmNlUGF0aCwKICAgIFEyMTguUnVudGltZUNvbnRyYWN0cy5yb290RnJhbWUgdGFyZ2V0UGF0aCAwICguaW5jIDEp4p+pCgovLS0gRmluaXRlIHN5bWJvbGljIHZhbGlkYXRpb24gYWdhaW5zdCB0aGUgZXhhY3QgUTIxOCB0YWJsZS4gLS8KdGhlb3JlbSBjaGVja2VkIDogUTIxOC5SdW50aW1lQ29udHJhY3RzLmNoZWNrIDI0MCBjb250cmFjdCA9IHRydWUgOj0gYnkKICBkZWNpZGUgK2tlcm5lbAoKLy0tIFRoZSBzb3VyY2UgaW5zdHJ1Y3Rpb24gaXMgcmVhbGl6ZWQgZm9yIGV2ZXJ5IGdhcCBhbmQgdmFsaWQgY29tcGxldGUgZmlsZS4gLS8KdGhlb3JlbSBsaXRlcmFsX3JlYWNoIChuIDogTmF0KSAodnMgOiBMaXN0IE5hdCkgKGh2IDogMTAgPD0gdnMubGVuZ3RoKSA6CiAgICBSZWFjaDEgUTIxOC5UYWJsZS5tYWNoaW5lCiAgICAgIChjb25jIG4gdnMgKFEyMTguUnVudGltZUNvbnRyYWN0cy5yb290RnJhbWUgc291cmNlUGF0aCkpCiAgICAgIChjb25jIG4gKGluY3IgMSB2cyArKyBbMV0pIChRMjE4LlJ1bnRpbWVDb250cmFjdHMucm9vdEZyYW1lIHRhcmdldFBhdGgpKSA6PSBieQogIGhhdmUgaCA6PSBRMjE4LlJ1bnRpbWVDb250cmFjdHMuc291bmQgMjQwIGNvbnRyYWN0IGNoZWNrZWQgbiB2cyDin6hodiwgdHJpdmlhbOKfqQogIGNoYW5nZSBSZWFjaDEgUTIxOC5UYWJsZS5tYWNoaW5lCiAgICAoY29uYyBuIHZzIChRMjE4LlJ1bnRpbWVDb250cmFjdHMucm9vdEZyYW1lIHNvdXJjZVBhdGgpKQogICAgKGNvbmMgbiB2cyAoUTIxOC5SdW50aW1lQ29udHJhY3RzLnJvb3RGcmFtZSB0YXJnZXRQYXRoIDAgKC5pbmMgMSkpKSBhdCBoCiAgcncgW1EyMTguUnVudGltZUNvbnRyYWN0cy5yb290X2ZyYW1lX2VmZmVjdCB0YXJnZXRQYXRoIChieSBkZWNpZGUpIDAgbiB2cyAoLmluYyAxKV0gYXQgaAogIHNpbXBhIG9ubHkgW05hdC5hZGRfemVybywgZWZmZWN0RmlsZV0gdXNpbmcgaAoKLy0tIFRoZSBleGFjdCBwaHlzaWNhbCBlZmZlY3QgaW5jcmVtZW50cyBzb3VyY2UgcmVnaXN0ZXIgOCBhbmQgcHJlc2VydmVzIHRoZSBvdGhlcnMuIC0vCnRoZW9yZW0gcmVnaXN0ZXJfZWZmZWN0ICh2cyA6IExpc3QgTmF0KSAoaHYgOiAxMCA8PSB2cy5sZW5ndGgpIDoKICAgIHJlYWRGaWxlIChpbmNyIDEgdnMgKysgWzFdKSA9CiAgICAgIHdyaXRlIChyZWFkRmlsZSB2cykgKDggOiBGaW4gOSkgKHJlYWRGaWxlIHZzICg4IDogRmluIDkpICsgMSkgOj0KICByZWFkRmlsZV9pbmNyZW1lbnRfd2l0aF9zcGFyZSB2cyAoTmF0LmxlX3RyYW5zIChieSBkZWNpZGUgOiA5IDw9IDEwKSBodikgKDggOiBGaW4gOSkKCi8tLSBUaGlzIGZpbGUgZWZmZWN0IGlzIHRoZSBzZW1hbnRpY3Mgb2YgQ0k4IHdpdGggc3VjY2Vzc29yIG9yZGluYWwgMjkuIC0vCnRoZW9yZW0gc291cmNlX2VmZmVjdCAodnMgOiBMaXN0IE5hdCkgKGh2IDogMTAgPD0gdnMubGVuZ3RoKSA6CiAgICBleGVjdXRlICguaW5jICg4IDogRmluIDkpIChzb21lIDI5KSkgKHJlYWRGaWxlIHZzKSA9CiAgICAgIOKfqC5hdCAyOSwgcmVhZEZpbGUgKGluY3IgMSB2cyArKyBbMV0p4p+pIDo9IGJ5CiAgZXhhY3QgY29uZ3JBcmcgKGZ1biByID0+ICjin6guYXQgMjksIHLin6kgOiBDb25maWd1cmF0aW9uKSkgKHJlZ2lzdGVyX2VmZmVjdCB2cyBodikuc3ltbQoKZW5kIFEyMTguU291cmNlU2l0ZTI4DQo=', 'Q218/SourceSite28Audit.lean': 'bW9kdWxlCnB1YmxpYyBpbXBvcnQgUTIxOC5Tb3VyY2VTaXRlMjgKCiNwcmludCBheGlvbXMgUTIxOC5Tb3VyY2VTaXRlMjguY2hlY2tlZAojcHJpbnQgYXhpb21zIFEyMTguU291cmNlU2l0ZTI4LmxpdGVyYWxfcmVhY2gKI3ByaW50IGF4aW9tcyBRMjE4LlNvdXJjZVNpdGUyOC5yZWdpc3Rlcl9lZmZlY3QKI3ByaW50IGF4aW9tcyBRMjE4LlNvdXJjZVNpdGUyOC5zb3VyY2VfZWZmZWN0CiNjaGVjayBRMjE4LlNvdXJjZVNpdGUyOC5saXRlcmFsX3JlYWNoCiNjaGVjayBRMjE4LlNvdXJjZVNpdGUyOC5zb3VyY2VfZWZmZWN0CgotLSBBIGRpZmZlcmVudCBwaHlzaWNhbCByZWdpc3RlciBlZmZlY3QgbXVzdCBub3QgdmFsaWRhdGUgYXMgdGhpcyBpbnN0cnVjdGlvbi4KZXhhbXBsZSA6IFEyMTguUnVudGltZUNvbnRyYWN0cy5jaGVjayAyNDAKICAgIOKfqG5vbmUsIFEyMTguUnVudGltZUNvbnRyYWN0cy5yb290RnJhbWUgUTIxOC5Tb3VyY2VTaXRlMjguc291cmNlUGF0aCwKICAgICAgUTIxOC5SdW50aW1lQ29udHJhY3RzLnJvb3RGcmFtZSBRMjE4LlNvdXJjZVNpdGUyOC50YXJnZXRQYXRoIDAgKC5pbmMgMinin6kgPSBmYWxzZSA6PSBieQogIGRlY2lkZSAra2VybmVsDQo='}
HASHES={'Q218/SourceSite28.lean': 'b19dab37f780e8abe5f26ba274d6417c1838a4801ce4ea695b8a691202d22278', 'Q218/SourceSite28Audit.lean': '9b951ad7613cba1c5e1f45ee9edf5db45c99ee013cd3cd4319d19a0fb411f2b9'}

import base64
OUT=Path('C:/K215Proof/Champions20261113/next-lemmas19');OUT.mkdir(parents=True,exist_ok=True)
STATE=OUT/'state.json';LOG=OUT/'driver.log'
assert hashlib.sha256((WS/'lake-manifest.json').read_bytes()).hexdigest()=='598ef51f792023cf8d71f32b174ecfdf4317e79bcb27ea423f454de66264cf3c'
actual=subprocess.check_output([str(GIT),'rev-parse','HEAD'],cwd=WS,text=True,timeout=30).strip();assert actual==PIN,actual
assert shutil.disk_usage(ROOT).free>4*2**30
for name,data in DATA.items():
 p=OUT/name;p.parent.mkdir(parents=True,exist_ok=True);source=base64.b64decode(data);assert hashlib.sha256(source).hexdigest()==HASHES[name]
 if p.exists():assert p.read_bytes()==source
 else:p.write_bytes(source)

# A module search root shadows later roots at the namespace directory. Stage
# the exact already compiled definitions alongside these new leaf modules.
cache_sources=[('Q218/Table',Path('C:/K215Proof/Champions20261113/next-lemmas15'),'a00853be8cac15f4cabeec614c90794a22e0b0519ea0537d1f68604baa421824'),('Q218/RuntimeContracts',Path('C:/K215Proof/Champions20261113/next-lemmas16'),'5a5f95285706899e9956734b3bf5a80688604a29e342e74c2cc57d8dd27e816b')]
staged=[]
for stem,base,expected in cache_sources:
 src=base/(stem+'.lean')
 assert hashlib.sha256(src.read_bytes()).hexdigest()==expected, str(src)
 assert (base/(stem+'.olean')).is_file(),stem
 for suffix in ['.lean','.olean','.olean.private','.olean.server','.ir','.ilean']:
  src=base/(stem+suffix)
  if src.is_file():
   dst=OUT/(stem+suffix);dst.parent.mkdir(parents=True,exist_ok=True)
   if dst.exists(): assert dst.read_bytes()==src.read_bytes()
   else: shutil.copyfile(src,dst)
   staged.append({'path':str(dst),'sha256':hashlib.sha256(dst.read_bytes()).hexdigest(),'bytes':dst.stat().st_size})
(OUT/'staged-caches.json').write_text(json.dumps(staged,indent=2)+'\n')

env['PATH']=str(TOOL/'bin')+';'+str(GIT.parent)+';'+env.get('PATH','')
query='import os,json;print(json.dumps({k:os.environ[k] for k in ["LEAN_PATH","LEAN_SYSROOT"] if k in os.environ}))'
extra=json.loads(subprocess.check_output([str(TOOL/'bin/lake.exe'),'env',os.sys.executable,'-c',query],cwd=WS,env=env,text=True,timeout=120));env.update(extra)
env['LEAN_PATH']=str(OUT)+';C:/K215Proof/Champions20261113/final-layout;C:/K215Proof/Champions20261113/preparation2;'+env.get('LEAN_PATH','')
results=[]
for name in DATA:
 LOG=OUT/(name+'.log');assert not LOG.exists(),str(LOG)
 rec={'name':name,'sha256':HASHES[name]};start=time.monotonic()
 try:
  run([TOOL/'bin/lean.exe','-j1','-M4096','-o',OUT/(name[:-5]+'.olean'),OUT/name],'CHECK_'+name,cwd=OUT,timeout=120);rec['pass']=True
 except Exception as ex:rec.update({'pass':False,'error':repr(ex)})
 rec['seconds']=time.monotonic()-start;rec['log']=LOG.read_text(encoding='utf-8',errors='replace') if LOG.exists() else ''
 results.append(rec);(OUT/'results.json').write_text(json.dumps(results,indent=2)+'\n')
 print('CHECK_RESULT='+json.dumps(rec),flush=True)
assert all(x['pass'] for x in results),'One or more Lean checks failed; inspect results.json'
