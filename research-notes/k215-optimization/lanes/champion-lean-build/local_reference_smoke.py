from pathlib import Path
import ctypes, ctypes.wintypes as wt, hashlib, json, os, shutil, subprocess, time
ROOT=Path(__file__).resolve().parents[2]
TOOL=Path('C:/Users/glaze/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean.exe')
version=subprocess.check_output([str(TOOL),'--version'],text=True).strip()
assert 'version 4.35.0,' in version
OUT=ROOT/'lanes/champion-lean-build'/('reference-smoke-'+time.strftime('%Y%m%dT%H%M%SZ',time.gmtime()));OUT.mkdir()
name='FirstOrder/Fol.lean'
src=ROOT/'lanes/champion-lean-build/semantic-reference/Logic/FirstOrder/Lean'/name
data=src.read_bytes();assert hashlib.sha256(data).hexdigest()=='84add1e8222f9f655e1dc252a826914623238b8e3e8169d18ed39f740b2bbacd'
dst=OUT/name;dst.parent.mkdir(parents=True);dst.write_bytes(data)
names=[name]
class Basic(ctypes.Structure):
 _fields_=[('PerProcessUserTimeLimit',ctypes.c_longlong),('PerJobUserTimeLimit',ctypes.c_longlong),('LimitFlags',wt.DWORD),('MinimumWorkingSetSize',ctypes.c_size_t),('MaximumWorkingSetSize',ctypes.c_size_t),('ActiveProcessLimit',wt.DWORD),('Affinity',ctypes.c_size_t),('PriorityClass',wt.DWORD),('SchedulingClass',wt.DWORD)]
class Counters(ctypes.Structure):
 _fields_=[(n,ctypes.c_ulonglong) for n in ['ReadOperationCount','WriteOperationCount','OtherOperationCount','ReadTransferCount','WriteTransferCount','OtherTransferCount']]
class Extended(ctypes.Structure):
 _fields_=[('BasicLimitInformation',Basic),('IoInfo',Counters),('ProcessMemoryLimit',ctypes.c_size_t),('JobMemoryLimit',ctypes.c_size_t),('PeakProcessMemoryUsed',ctypes.c_size_t),('PeakJobMemoryUsed',ctypes.c_size_t)]
k=ctypes.WinDLL('kernel32',use_last_error=True)
k.CreateJobObjectW.restype=wt.HANDLE;k.CreateJobObjectW.argtypes=[ctypes.c_void_p,wt.LPCWSTR]
k.SetInformationJobObject.argtypes=[wt.HANDLE,ctypes.c_int,ctypes.c_void_p,wt.DWORD]
k.QueryInformationJobObject.argtypes=[wt.HANDLE,ctypes.c_int,ctypes.c_void_p,wt.DWORD,ctypes.c_void_p]
k.AssignProcessToJobObject.argtypes=[wt.HANDLE,wt.HANDLE];k.CloseHandle.argtypes=[wt.HANDLE]
env=dict(os.environ);env['LEAN_PATH']=str(OUT);env['LEAN_SYSROOT']=str(TOOL.parent.parent)
class MemoryStatus(ctypes.Structure):
 _fields_=[('dwLength',wt.DWORD),('dwMemoryLoad',wt.DWORD),('ullTotalPhys',ctypes.c_ulonglong),('ullAvailPhys',ctypes.c_ulonglong),('ullTotalPageFile',ctypes.c_ulonglong),('ullAvailPageFile',ctypes.c_ulonglong),('ullTotalVirtual',ctypes.c_ulonglong),('ullAvailVirtual',ctypes.c_ulonglong),('ullAvailExtendedVirtual',ctypes.c_ulonglong)]
def free_ram():
 m=MemoryStatus();m.dwLength=ctypes.sizeof(m)
 if not k.GlobalMemoryStatusEx(ctypes.byref(m)):raise ctypes.WinError(ctypes.get_last_error())
 return m.ullAvailPhys
assert free_ram()>3*2**30
campaign_start=time.monotonic()
results=[]
for name in names:
 assert free_ram()>3*2**30
 assert time.monotonic()-campaign_start<180
 assert shutil.disk_usage(OUT).free>4*2**30
 src=OUT/name;log=src.with_suffix('.log');job=k.CreateJobObjectW(None,None);limits=Extended()
 limits.BasicLimitInformation.LimitFlags=0x2300;limits.ProcessMemoryLimit=512*2**20;limits.JobMemoryLimit=512*2**20
 assert job and k.SetInformationJobObject(job,9,ctypes.byref(limits),ctypes.sizeof(limits))
 start=time.monotonic();rec={'name':name,'sha256':hashlib.sha256(src.read_bytes()).hexdigest()};p=None
 try:
  with log.open('wb') as f:
   p=subprocess.Popen([str(TOOL),'-j1','-M384','-o',str(src.with_suffix('.olean')),str(src)],cwd=OUT,env=env,stdout=f,stderr=subprocess.STDOUT)
   if not k.AssignProcessToJobObject(job,wt.HANDLE(int(p._handle))):p.kill();raise ctypes.WinError(ctypes.get_last_error())
   while p.poll() is None:
    if free_ram()<3*2**30:raise RuntimeError('3-GiB free RAM reserve reached')
    if time.monotonic()-start>30:raise RuntimeError('30-second bound reached')
    if log.stat().st_size>2**20:raise RuntimeError('1-MiB log bound reached')
    if sum(x.stat().st_size for x in OUT.rglob('*') if x.is_file())>50*2**20:raise RuntimeError('50-MiB total output bound reached')
    time.sleep(.1)
   rec['exit_code']=p.returncode;rec['pass']=p.returncode==0
 except Exception as ex: rec.update({'pass':False,'error':repr(ex)})
 finally:
  peak=Extended();k.QueryInformationJobObject(job,9,ctypes.byref(peak),ctypes.sizeof(peak),None)
  rec['peak_memory_bytes']=peak.PeakJobMemoryUsed;k.CloseHandle(job)
  if p is not None:p.wait(timeout=10)
 rec['seconds']=round(time.monotonic()-start,3);rec['log']=log.read_text(encoding='utf-8',errors='replace')
 results.append(rec);(OUT/'results.json').write_text(json.dumps({'toolchain':version,'results':results},indent=2)+'\n')
 print(json.dumps(rec),flush=True)
 if not rec['pass']:break
print('OUTPUT='+str(OUT),flush=True)
