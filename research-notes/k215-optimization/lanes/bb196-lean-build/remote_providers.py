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
LOG=ROOT/'probe-driver.log';STATE=ROOT/'provider-state.json';PROBES=ROOT/'probes';PROBES.mkdir(exist_ok=True)
start=time.monotonic()
while True:
 state=json.loads((ROOT/'bootstrap-state.json').read_text())
 if state['phase']=='READY_FOR_OMEGA_PROBE':break
 if state['phase']=='FAILED':raise RuntimeError('Bootstrap failed; see retained log')
 if time.monotonic()-start>14400:raise RuntimeError('Bootstrap wait expired')
 time.sleep(15)
env['PATH']=str(ROOT/'tools/curl-8.23.0_9-win64-mingw/bin')+';'+str(TOOL/'bin')+';'+str(GIT.parent)+';'+env.get('PATH','')
lake=TOOL/'bin/lake.exe';lean=TOOL/'bin/lean.exe'
query='import os,json;print(json.dumps({k:os.environ[k] for k in ["LEAN_PATH","LEAN_SYSROOT"] if k in os.environ}))'
extra=json.loads(subprocess.check_output([str(lake),'env',str(Path(os.sys.executable)),'-c',query],cwd=WS,env=env,text=True,timeout=120))
env.update(extra);env['LEAN_PATH']=str(PROBES)+';'+env.get('LEAN_PATH','')
results=[]
def probe(name):
 global LOG
 LOG=ROOT/(name+'-provider.log');path=PROBES/(name+'.lean');stamp=time.monotonic();record={'name':name,'source_sha256':hashlib.sha256(path.read_bytes()).hexdigest()}
 try:
  run([lean,'-j1','-M8192','-o',PROBES/(name+'.olean'),path],'compile_'+name,cwd=PROBES,timeout=600);record['pass']=True
 except Exception as ex:record.update({'pass':False,'error':repr(ex)})
 record['seconds']=time.monotonic()-stamp;record['log']=LOG.read_text(encoding='utf-8',errors='replace');results.append(record)
 (ROOT/'provider-results.json').write_text(json.dumps(results,indent=2)+'\n');print(json.dumps(record),flush=True)
import re

def wait_module(name):
 note('waiting_'+name)
 stamp=time.monotonic()
 while True:
  obj=WS/'.lake/build/lib/lean'/Path(name.replace('.', '/')+'.olean')
  log=(ROOT/'endpoint-build.log').read_text(encoding='utf-8',errors='replace')
  if obj.is_file() and re.search(r'\bBuilt\s+'+re.escape(name)+r'(?:\s|$)',log):
   note('ready_'+name);return
  s=json.loads((ROOT/'endpoint-state.json').read_text())
  if s['phase']=='FAILED':raise RuntimeError('Pinned endpoint build failed; do not bypass it')
  if time.monotonic()-stamp>10800:raise RuntimeError('Pinned module wait expired')
  time.sleep(5)
probe('WithinModelProbe')
wait_module('PA196.Arithmetic.Truth')
probe('LiteralBound')
if results[-1]['pass']:
 wait_module('PA196.Independence')
 probe('EndpointProvider')
 if results[-1]['pass']:probe('_EndpointProviderAudit')
note('PROVIDER_BATCH_COMPLETE',results=[{'name':r['name'],'pass':r['pass'],'seconds':r['seconds']} for r in results])
