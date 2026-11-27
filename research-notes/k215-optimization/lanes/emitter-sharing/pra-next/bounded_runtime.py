from pathlib import Path
import sys,json,time,subprocess,ctypes
from ctypes import wintypes
H=Path(__file__).resolve().parent
class PMC(ctypes.Structure):
 _fields_=[('cb',wintypes.DWORD),('PageFaultCount',wintypes.DWORD)]+[(x,ctypes.c_size_t)for x in ['PeakWorkingSetSize','WorkingSetSize','QuotaPeakPagedPoolUsage','QuotaPagedPoolUsage','QuotaPeakNonPagedPoolUsage','QuotaNonPagedPoolUsage','PagefileUsage','PeakPagefileUsage']]
mem=ctypes.WinDLL('psapi').GetProcessMemoryInfo;mem.argtypes=[wintypes.HANDLE,ctypes.POINTER(PMC),wintypes.DWORD]
name=sys.argv[1];A=H/(name+'-cb0-allocation')
cmd=[sys.executable,'-X','utf8','-B',str(H.parents[1]/'pra-machine/check_pra_runtime64.py'),'--source',str(H/(name+'.sites.json')),'--table',str(A/'candidate.native.tm'),'--output',str(A/'runtime64.json')]
p=subprocess.Popen(cmd,stdout=subprocess.PIPE,stderr=subprocess.PIPE,text=True);start=time.monotonic();peak=0
while p.poll() is None:
 q=PMC();q.cb=ctypes.sizeof(q)
 if mem(wintypes.HANDLE(int(p._handle)),ctypes.byref(q),q.cb):peak=max(peak,q.PeakWorkingSetSize)
 if time.monotonic()-start>30 or peak>512*1024**2:
  p.kill();raise RuntimeError('Bounded runtime limit exceeded')
 time.sleep(.05)
o,e=p.communicate();print(o);assert p.returncode==0,e
(A/'runtime-resources.json').write_text(json.dumps({'wall_seconds':time.monotonic()-start,'peak_working_set_bytes':peak,'time_cap_seconds':30,'memory_cap_bytes':512*1024**2,'exit_code':p.returncode},indent=2)+'\n')
