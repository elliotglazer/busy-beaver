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
try:
 assert GIT.is_file(),GIT
 if not(TOOL/'bin/lean.exe').is_file():
  if shutil.disk_usage(ROOT).free<14*2**30:raise RuntimeError('Insufficient disk for toolchain plus targeted cache')
  archive=ROOT/'lean-4.35.0-windows.zip';expected='5fc033e93e1a7bc59c5ebf311103d2c9cd18d4b3eddda4ffa3414e8adb0ef79e'
  note('download_Lean435',expected_bytes=902262322)
  h=hashlib.sha256();total=0
  with urllib.request.urlopen('https://github.com/leanprover/lean4/releases/download/v4.35.0/lean-4.35.0-windows.zip',timeout=60)as r,archive.open('wb')as f:
   while chunk:=r.read(1024*1024):
    total+=len(chunk);assert total<=902262322;h.update(chunk);f.write(chunk)
    if total%(128*1024*1024)==0:note('download_Lean435',bytes=total)
  assert total==902262322 and h.hexdigest()==expected
  note('extract_verified_Lean435')
  with zipfile.ZipFile(archive)as z:
   assert all(not Path(x.filename).is_absolute()and '..'not in Path(x.filename).parts for x in z.infolist());z.extractall(ROOT/'toolchains')
  assert(TOOL/'bin/lean.exe').is_file()
 env['PATH']=str(ROOT/'tools/curl-8.23.0_9-win64-mingw/bin')+';'+str(TOOL/'bin')+';'+str(GIT.parent)+';'+env.get('PATH','')
 version=subprocess.check_output([str(TOOL/'bin/lean.exe'),'--version'],text=True);assert '4.35.0' in version and 'eb6cafb7290e8bd5f2937522d8d804f58f02bafc'in version
 if not WS.exists():
  run([GIT,'init',WS],'git_init',timeout=120);run([GIT,'-C',WS,'remote','add','origin','https://github.com/jamesyc/BusyBeaver.git'],'git_remote',timeout=120)
 head=subprocess.run([str(GIT),'-C',str(WS),'rev-parse','HEAD'],stdout=subprocess.PIPE,stderr=subprocess.DEVNULL,text=True).stdout.strip()
 if head!=PIN:
  run([GIT,'-C',WS,'fetch','--depth=1','origin',PIN],'git_fetch',timeout=300);run([GIT,'-C',WS,'checkout','--detach','FETCH_HEAD'],'git_checkout',timeout=120)
 assert subprocess.check_output([str(GIT),'-C',str(WS),'rev-parse','HEAD'],text=True).strip()==PIN
 manifest_before=hashlib.sha256((WS/'lake-manifest.json').read_bytes()).hexdigest();lake=TOOL/'bin/lake.exe'
 roots=json.loads((ROOT/'cache-roots.json').read_text())
 run([lake,'exe','cache','get',*roots],'targeted_mathlib_cache',cwd=WS,timeout=3600)
 assert hashlib.sha256((WS/'lake-manifest.json').read_bytes()).hexdigest()==manifest_before
 run([lake,'build','+Foundation.FirstOrder.Arithmetic.Q.Basic:olean','+Foundation.FirstOrder.Arithmetic.Exponential.Log:olean','+M6PA.Theory:olean'],'weak_theory_dependencies',cwd=WS,timeout=10800)
 note('READY_FOR_OMEGA_PROBE',source_pin=PIN,toolchain=version.strip(),memory_job_gib=96,memory_process_gib=16,free_bytes=shutil.disk_usage(ROOT).free)
except BaseException as ex:
 note('FAILED',error=repr(ex));raise
