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

DATA={'Champion/PRA243/Proof/OccurrenceTupleAssembly.lean': 'bW9kdWxlCgpwdWJsaWMgaW1wb3J0IENoYW1waW9uLlBSQTI0My5Qcm9vZi5JbmRleGVkVHVwbGVSZWFkaW5nCnB1YmxpYyBpbXBvcnQgQ2hhbXBpb24uUFJBMjQzLlByb29mLkNsb3NlZFNvdXJjZUluZGljZXMKCi8tIQpBc3NlbWJsZSB0aGUgYWN0dWFsIGZpbml0ZSB0dXBsZSBsaXN0cyBhdCBvcmlnaW5hbCBzb3VyY2UtbGlzdCBwb3NpdGlvbnMuCkFsaWdubWVudCBwcmVjZWRlcyBncm91bmRpbmcsIHNvIHRoZSBleGlzdGluZyBjaGVja2VkIHBlcm11dGF0aW9uIG9wZXJhdGlvbgpwcmVzZXJ2ZXMgZXZlcnkgZHVwbGljYXRlIHNvdXJjZSBvY2N1cnJlbmNlLiBUaGUgc2VwYXJhdGUgc2VxdWVudCBmYWxzdW0KZW50cnkgY29udHJpYnV0ZXMgbm8gdHVwbGU7IGFuIGFyaXR5LXplcm8gZmFsc3VtIG1hdHJpeCByZW1haW5zIGEgbWF0cml4LgotLwoKQFtleHBvc2VdIHB1YmxpYyBzZWN0aW9uCgpuYW1lc3BhY2UgUFJBMjQzLkhlcmJyYW5kCgpvcGVuIEZGTC5GaXJzdE9yZGVyCgp2YXJpYWJsZSB7TCA6IExhbmd1YWdlfQoKLy0tIEEgcXVhbnRpZmllci1mcmVlIG1hdHJpeCBpcyBpbiB0aGUgZXhhY3QgZXhpc3RlbnRpYWwtb25seSBmcmFnbWVudC4gLS8KdGhlb3JlbSBRdWFudGlmaWVyRnJlZS5leGlzdGVudGlhbE9ubHkge24gOiBOYXR9IChBIDogU2VtaXByb3Bvc2l0aW9uIEwgbikgOgogICAgUXVhbnRpZmllckZyZWUgQSDihpIgRXhpc3RlbnRpYWxPbmx5IEwgQSA6PSBieQogIGluZHVjdGlvbiBBIHdpdGgKICB8IHZlcnVtID0+IGV4YWN0IGZ1biBfID0+IC52ZXJ1bQogIHwgZmFsc3VtID0+IGV4YWN0IGZ1biBfID0+IC5mYWxzdW0KICB8IHJlbCByIHRzID0+IGV4YWN0IGZ1biBfID0+IC5yZWwgciB0cwogIHwgbnJlbCByIHRzID0+IGV4YWN0IGZ1biBfID0+IC5ucmVsIHIgdHMKICB8IGFuZCBBIEIgaWhBIGloQiA9PiBleGFjdCBmdW4gaCA9PiAuYW5kIChpaEEgaC4xKSAoaWhCIGguMikKICB8IG9yIEEgQiBpaEEgaWhCID0+IGV4YWN0IGZ1biBoID0+IC5vciAoaWhBIGguMSkgKGloQiBoLjIpCiAgfCBhbGwgQSBpaCA9PiBleGFjdCBmdW4gaCA9PiBGYWxzZS5lbGltIGgKICB8IGV4cyBBIGloID0+IGV4YWN0IGZ1biBoID0+IEZhbHNlLmVsaW0gaAoKLy0tIENsb3NpbmcgYWxsIHJlbWFpbmluZyBib3VuZCBzbG90cyBpbnRyb2R1Y2VzIG9ubHkgZXhpc3RlbnRpYWwgcXVhbnRpZmllcnMuIC0vCnRoZW9yZW0gZXhpc3RlbnRpYWxPbmx5X2V4c0Nsb3N1cmUgKG4gOiBOYXQpIDoKICAgIOKIgCAoQSA6IFNlbWlwcm9wb3NpdGlvbiBMIG4pLCBFeGlzdGVudGlhbE9ubHkgTCBBIOKGkgogICAgICBFeGlzdGVudGlhbE9ubHkgTCAoZXhzQ2xvc3VyZSBBKSA6PSBieQogIGluZHVjdGlvbiBuIHdpdGgKICB8IHplcm8gPT4gZXhhY3QgZnVuIF8gaCA9PiBoCiAgfCBzdWNjIG4gaWggPT4gZXhhY3QgZnVuIEEgaCA9PiBpaCAoU2VtaWZvcm11bGEuZXhzIEEpICguZXhzIGgpCgovLS0gRXhpc3RlbnRpYWwgY2xvc3VyZSBjaGFuZ2VzIGJvdW5kIHNsb3RzIGFuZCBwcmVzZXJ2ZXMgdGhlIGZyZWUtdmFyaWFibGUgc2V0LiAtLwp0aGVvcmVtIGV4c0Nsb3N1cmVfZnJlZVZhcmlhYmxlcyAobiA6IE5hdCkgOgogICAg4oiAIChBIDogU2VtaXByb3Bvc2l0aW9uIEwgbiksIChleHNDbG9zdXJlIEEpLmZyZWVWYXJpYWJsZXMgPSBBLmZyZWVWYXJpYWJsZXMgOj0gYnkKICBpbmR1Y3Rpb24gbiB3aXRoCiAgfCB6ZXJvID0+IGV4YWN0IGZ1biBfID0+IHJmbAogIHwgc3VjYyBuIGloID0+CiAgICAgIGludHJvIEEKICAgICAgZXhhY3QgKGloIChTZW1pZm9ybXVsYS5leHMgQSkpLnRyYW5zIChTZW1pZm9ybXVsYS5mcmVlVmFyaWFibGVzX2V4cyBBKQoKLy0tIFRoZSBleGFjdCBvcmlnaW5hbCBjbG9zZWQgbWF0cml4LCB3aXRoIGl0cyBsaXRlcmFsIGFyaXR5IGFuZCBRRiBzeW50YXguIC0vCnN0cnVjdHVyZSBDbG9zZWRTb3VyY2VNYXRyaXggKEwgOiBMYW5ndWFnZSkgOiBUeXBlIF8gd2hlcmUKICBhcml0eSA6IE5hdAogIG1hdHJpeCA6IFNlbWlzZW50ZW5jZSBMIGFyaXR5CiAgcXVhbnRpZmllckZyZWUgOiBRdWFudGlmaWVyRnJlZSBtYXRyaXgKCm5hbWVzcGFjZSBDbG9zZWRTb3VyY2VNYXRyaXgKCmRlZiBmb3JtdWxhIChtIDogQ2xvc2VkU291cmNlTWF0cml4IEwpIDogUHJvcG9zaXRpb24gTCA6PQogIGV4c0Nsb3N1cmUgKFNlbWlmb3JtdWxhLmVtYiBtLm1hdHJpeCkKCnRoZW9yZW0gZm9ybXVsYV9mcmFnbWVudCAobSA6IENsb3NlZFNvdXJjZU1hdHJpeCBMKSA6CiAgICBFeGlzdGVudGlhbE9ubHkgTCBtLmZvcm11bGEgOj0KICBleGlzdGVudGlhbE9ubHlfZXhzQ2xvc3VyZSBtLmFyaXR5IChTZW1pZm9ybXVsYS5lbWIgbS5tYXRyaXgpCiAgICAoUXVhbnRpZmllckZyZWUuZXhpc3RlbnRpYWxPbmx5IChTZW1pZm9ybXVsYS5lbWIgbS5tYXRyaXgpCiAgICAgIChRdWFudGlmaWVyRnJlZS5yZXdBdXggbS5tYXRyaXggUmV3LmVtYiBtLnF1YW50aWZpZXJGcmVlKSkKCnRoZW9yZW0gZm9ybXVsYV9jbG9zZWQgKG0gOiBDbG9zZWRTb3VyY2VNYXRyaXggTCkgOgogICAgbS5mb3JtdWxhLmZyZWVWYXJpYWJsZXMgPSDiiIUgOj0KICAoZXhzQ2xvc3VyZV9mcmVlVmFyaWFibGVzIG0uYXJpdHkgKFNlbWlmb3JtdWxhLmVtYiBtLm1hdHJpeCkpLnRyYW5zCiAgICAoU2VtaWZvcm11bGEuZnJlZVZhcmlhYmxlc19lbWIgbS5tYXRyaXgpCgplbmQgQ2xvc2VkU291cmNlTWF0cml4CgovLS0KQSBzb3VyY2UtbGlzdCBvY2N1cnJlbmNlIGlzIGVpdGhlciBhbiBvcmlnaW5hbCBtYXRyaXggb3IgdGhlIHNlcGFyYXRlIGZhbHN1bQpjb25jbHVzaW9uIG9mIGEgcmVmdXRhdGlvbiBzZXF1ZW50LiBObyB0d28gZXF1YWwgb2NjdXJyZW5jZXMgYXJlIGlkZW50aWZpZWQuCi0vCmluZHVjdGl2ZSBTb3VyY2VPY2N1cnJlbmNlIChMIDogTGFuZ3VhZ2UpIDogVHlwZSBfCiAgfCBtYXRyaXggKG0gOiBDbG9zZWRTb3VyY2VNYXRyaXggTCkKICB8IGZhbHN1bQoKbmFtZXNwYWNlIFNvdXJjZU9jY3VycmVuY2UKCmRlZiBmb3JtdWxhIDogU291cmNlT2NjdXJyZW5jZSBMIOKGkiBQcm9wb3NpdGlvbiBMCiAgfCAubWF0cml4IG0gPT4gbS5mb3JtdWxhCiAgfCAuZmFsc3VtID0+IC5mYWxzdW0KCnRoZW9yZW0gZm9ybXVsYV9mcmFnbWVudCAocyA6IFNvdXJjZU9jY3VycmVuY2UgTCkgOiBFeGlzdGVudGlhbE9ubHkgTCBzLmZvcm11bGEgOj0gYnkKICBjYXNlcyBzIHdpdGgKICB8IG1hdHJpeCBtID0+IGV4YWN0IG0uZm9ybXVsYV9mcmFnbWVudAogIHwgZmFsc3VtID0+IGV4YWN0IC5mYWxzdW0KCnRoZW9yZW0gZm9ybXVsYV9jbG9zZWQgKHMgOiBTb3VyY2VPY2N1cnJlbmNlIEwpIDogcy5mb3JtdWxhLmZyZWVWYXJpYWJsZXMgPSDiiIUgOj0gYnkKICBjYXNlcyBzIHdpdGgKICB8IG1hdHJpeCBtID0+IGV4YWN0IG0uZm9ybXVsYV9jbG9zZWQKICB8IGZhbHN1bSA9PiByZmwKCmVuZCBTb3VyY2VPY2N1cnJlbmNlCgovLS0KQSBmaW5pdGUgbGlzdCBvZiBmaW5pdGUgdHVwbGUgbGlzdHMsIGluZGV4ZWQgYnkgdGhlIG9yaWdpbmFsIG9yZGVyZWQgc291cmNlcy4KQXQgcG9zaXRpb24gaiwgZWFjaCBzdG9yZWQgVHVwbGVMZWFmIGhhcyB0aGF0IGV4YWN0IHNvdXJjZSBpbmRleCBhbmQgbWF0cml4LgpUaGUgZmFsc3VtIGNvbnN0cnVjdG9yIHJldGFpbnMgaXRzIHBvc2l0aW9uIGJ1dCBoYXMgbm8gdHVwbGUgbGlzdC4KLS8KaW5kdWN0aXZlIE9jY3VycmVuY2VUdXBsZUZhbWlseSAoTCA6IExhbmd1YWdlKSA6CiAgICBOYXQg4oaSIExpc3QgKFNvdXJjZU9jY3VycmVuY2UgTCkg4oaSIFR5cGUgXwogIHwgbmlsIChqIDogTmF0KSA6IE9jY3VycmVuY2VUdXBsZUZhbWlseSBMIGogW10KICB8IG1hdHJpeCB7aiA6IE5hdH0ge3NvdXJjZXMgOiBMaXN0IChTb3VyY2VPY2N1cnJlbmNlIEwpfQogICAgICAobSA6IENsb3NlZFNvdXJjZU1hdHJpeCBMKQogICAgICAobGVhdmVzIDogTGlzdCAoVHVwbGVMZWFmIEwgaiBtLm1hdHJpeCkpCiAgICAgICh0YWlsIDogT2NjdXJyZW5jZVR1cGxlRmFtaWx5IEwgKGogKyAxKSBzb3VyY2VzKSA6CiAgICAgIE9jY3VycmVuY2VUdXBsZUZhbWlseSBMIGogKC5tYXRyaXggbSA6OiBzb3VyY2VzKQogIHwgZmFsc3VtIHtqIDogTmF0fSB7c291cmNlcyA6IExpc3QgKFNvdXJjZU9jY3VycmVuY2UgTCl9CiAgICAgICh0YWlsIDogT2NjdXJyZW5jZVR1cGxlRmFtaWx5IEwgKGogKyAxKSBzb3VyY2VzKSA6CiAgICAgIE9jY3VycmVuY2VUdXBsZUZhbWlseSBMIGogKC5mYWxzdW0gOjogc291cmNlcykKCm5hbWVzcGFjZSBPY2N1cnJlbmNlVHVwbGVGYW1pbHkKCi8tLSBEaXNqb2luIHRoZSBhY3R1YWwgcGVyLW9jY3VycmVuY2UgdHVwbGUgbGlzdHMsIHJldGFpbmluZyB0aGVpciBsaXN0IG9yZGVyLiAtLwpkZWYgaG9sZHMgKHYgOiBBdG9tVmFsdWF0aW9uIEwpIHtqIDogTmF0fSB7c291cmNlcyA6IExpc3QgKFNvdXJjZU9jY3VycmVuY2UgTCl9CiAgICAoZmFtaWx5IDogT2NjdXJyZW5jZVR1cGxlRmFtaWx5IEwgaiBzb3VyY2VzKSA6IFByb3AgOj0KICBtYXRjaCBmYW1pbHkgd2l0aAogIHwgLm5pbCBfID0+IEZhbHNlCiAgfCAubWF0cml4IF8gbGVhdmVzIHRhaWwgPT4gVHVwbGVMZWFmLmxpc3RIb2xkcyB2IGxlYXZlcyDiiKggdGFpbC5ob2xkcyB2CiAgfCAuZmFsc3VtIHRhaWwgPT4gdGFpbC5ob2xkcyB2CgpkZWYgdmFsaWQge2ogOiBOYXR9IHtzb3VyY2VzIDogTGlzdCAoU291cmNlT2NjdXJyZW5jZSBMKX0KICAgIChmYW1pbHkgOiBPY2N1cnJlbmNlVHVwbGVGYW1pbHkgTCBqIHNvdXJjZXMpIDogUHJvcCA6PQogIOKIgCB2IDogQXRvbVZhbHVhdGlvbiBMLCBmYW1pbHkuaG9sZHMgdgoKZW5kIE9jY3VycmVuY2VUdXBsZUZhbWlseQoKLy0tIENvbGxlY3QgZnJvbSBlYWNoIGFjdHVhbCBleHBhbnNpb24gaW4gdGhlIG9yaWdpbmFsIG9yZGVyZWQgY29udGV4dC4gLS8KZGVmIGNvbGxlY3RPY2N1cnJlbmNlRmFtaWx5IChqIDogTmF0KSAoc291cmNlcyA6IExpc3QgKFNvdXJjZU9jY3VycmVuY2UgTCkpCiAgICAoZSA6IENvbnRleHRFeHBhbnNpb24gTCAoc291cmNlcy5tYXAgU291cmNlT2NjdXJyZW5jZS5mb3JtdWxhKSkgOgogICAgZS5Hcm91bmQg4oaSIE9jY3VycmVuY2VUdXBsZUZhbWlseSBMIGogc291cmNlcyA6PQogIG1hdGNoIHNvdXJjZXMsIGUgd2l0aAogIHwgW10sIC5uaWwgPT4gZnVuIF8gPT4gLm5pbCBqCiAgfCAubWF0cml4IG0gOjogcmVzdCwgLmNvbnMgaGVhZCB0YWlsID0+IGZ1biBoZSA9PgogICAgICAubWF0cml4IG0gKHR1cGxlTGVhdmVzIG0uYXJpdHkgaiBtLm1hdHJpeCBtLnF1YW50aWZpZXJGcmVlIGhlYWQgaGUuMSkKICAgICAgICAoY29sbGVjdE9jY3VycmVuY2VGYW1pbHkgKGogKyAxKSByZXN0IHRhaWwgaGUuMikKICB8IC5mYWxzdW0gOjogcmVzdCwgLmNvbnMgXyB0YWlsID0+IGZ1biBoZSA9PgogICAgICAuZmFsc3VtIChjb2xsZWN0T2NjdXJyZW5jZUZhbWlseSAoaiArIDEpIHJlc3QgdGFpbCBoZS4yKQp0ZXJtaW5hdGlvbl9ieSBzdHJ1Y3R1cmFsIHNvdXJjZXMKCi8tLQpBbGwgb3JpZ2luYWwgbWF0cml4IHJlYWRpbmdzIGFyZSBldmFsdWF0ZWQgYXQgdGhlIHNhbWUgYXRvbSB2YWx1YXRpb24uIFRoZQpzZXBhcmF0ZSBmYWxzdW0gY29udHJpYnV0ZXMgRmFsc2UsIHdoaWxlIGEgZmFsc3VtIG1hdHJpeCBpcyBjb2xsZWN0ZWQgbm9ybWFsbHkuCi0vCnRoZW9yZW0gY29sbGVjdE9jY3VycmVuY2VGYW1pbHlfaG9sZHMgKGogOiBOYXQpCiAgICAoc291cmNlcyA6IExpc3QgKFNvdXJjZU9jY3VycmVuY2UgTCkpCiAgICAoZSA6IENvbnRleHRFeHBhbnNpb24gTCAoc291cmNlcy5tYXAgU291cmNlT2NjdXJyZW5jZS5mb3JtdWxhKSkKICAgIChoZSA6IGUuR3JvdW5kKSAodiA6IEF0b21WYWx1YXRpb24gTCkgOgogICAgKGNvbGxlY3RPY2N1cnJlbmNlRmFtaWx5IGogc291cmNlcyBlIGhlKS5ob2xkcyB2IOKGlCBlLmhvbGRzIHYgOj0KICBtYXRjaCBzb3VyY2VzLCBlLCBoZSB3aXRoCiAgfCBbXSwgLm5pbCwgXyA9PiBJZmYucmZsCiAgfCAubWF0cml4IG0gOjogcmVzdCwgLmNvbnMgaGVhZCB0YWlsLCBoZSA9PgogICAgICBvcl9jb25nciAodHVwbGVMZWF2ZXNfaG9sZHMgbS5hcml0eSBqIG0ubWF0cml4IG0ucXVhbnRpZmllckZyZWUgaGVhZCBoZS4xIHYpCiAgICAgICAgKGNvbGxlY3RPY2N1cnJlbmNlRmFtaWx5X2hvbGRzIChqICsgMSkgcmVzdCB0YWlsIGhlLjIgdikKICB8IC5mYWxzdW0gOjogcmVzdCwgLmNvbnMgLmZhbHN1bSB0YWlsLCBoZSA9PgogICAgICAoY29sbGVjdE9jY3VycmVuY2VGYW1pbHlfaG9sZHMgKGogKyAxKSByZXN0IHRhaWwgaGUuMiB2KS50cmFucwogICAgICAgIOKfqE9yLmluciwgZnVuIGggPT4gaC5lbGltIEZhbHNlLmVsaW0gaWTin6kKdGVybWluYXRpb25fYnkgc3RydWN0dXJhbCBzb3VyY2VzCgp0aGVvcmVtIGNvbGxlY3RPY2N1cnJlbmNlRmFtaWx5X3ZhbGlkIChqIDogTmF0KQogICAgKHNvdXJjZXMgOiBMaXN0IChTb3VyY2VPY2N1cnJlbmNlIEwpKQogICAgKGUgOiBDb250ZXh0RXhwYW5zaW9uIEwgKHNvdXJjZXMubWFwIFNvdXJjZU9jY3VycmVuY2UuZm9ybXVsYSkpCiAgICAoaGUgOiBlLkdyb3VuZCkgKGh2IDogZS52YWxpZCkgOgogICAgKGNvbGxlY3RPY2N1cnJlbmNlRmFtaWx5IGogc291cmNlcyBlIGhlKS52YWxpZCA6PSBieQogIGludHJvIHYKICBleGFjdCAoY29sbGVjdE9jY3VycmVuY2VGYW1pbHlfaG9sZHMgaiBzb3VyY2VzIGUgaGUgdikubXByIChodiB2KQoKLy0tCkNvbnN1bWUgdGhlIGFjdHVhbCBjdXQtZnJlZSBMSyBleHRyYWN0aW9uLiBUaGUgb25seSBsaXN0IGludGVyZmFjZSBpcyBleGFjdAplcXVhbGl0eSB3aXRoIHRoZSBpbnB1dCBzZXF1ZW50IGFzIGEgbXVsdGlzZXQuIEZyYWdtZW50IG1lbWJlcnNoaXAsIGNsb3NlZG5lc3MsCmFsaWdubWVudCB2YWxpZGl0eSwgZ3JvdW5kaW5nIGFuZCB0aGUgdHVwbGUtZmFtaWx5IHZhbGlkaXR5IGFyZSBhbGwgZGVyaXZlZC4KVGhlIHJldHVybmVkIGZhbWlseSByZXRhaW5zIHRoZSBzdXBwbGllZCBzb3VyY2Ugb3JkZXIsIGluY2x1ZGluZyBkdXBsaWNhdGVzLgotLwpkZWYgZXh0cmFjdGVkT2NjdXJyZW5jZVR1cGxlcyBbTC5EZWNpZGFibGVFcV0gKHplcm8gOiBDbG9zZWRUZXJtIEwpCiAgICAoc291cmNlcyA6IExpc3QgKFNvdXJjZU9jY3VycmVuY2UgTCkpIHtHYW1tYSA6IExLLlNlcXVlbnQgTH0KICAgIChkIDogTEsuRGVyaXZhdGlvbiBHYW1tYSkgKGhjdXQgOiBkLklzQ3V0RnJlZSkKICAgIChoR2FtbWEgOiAoc291cmNlcy5tYXAgU291cmNlT2NjdXJyZW5jZS5mb3JtdWxhIDoKICAgICAgTXVsdGlzZXQgKFByb3Bvc2l0aW9uIEwpKSA9IEdhbW1hKSA6CiAgICB7ZmFtaWx5IDogT2NjdXJyZW5jZVR1cGxlRmFtaWx5IEwgMCBzb3VyY2VzIC8vIGZhbWlseS52YWxpZH0gOj0gYnkKICBoYXZlIGhmcmFnIDogU2VxdWVudEZyYWdtZW50IEdhbW1hIDo9IGJ5CiAgICBpbnRybyBBIGhBCiAgICBydyBb4oaQIGhHYW1tYV0gYXQgaEEKICAgIGhhdmUgaG0gOiBBIOKIiCBzb3VyY2VzLm1hcCBTb3VyY2VPY2N1cnJlbmNlLmZvcm11bGEgOj0gTXVsdGlzZXQubWVtX2NvZS5tcCBoQQogICAgb2J0YWluIOKfqHMsIF8sIGhz4p+pIDo9IExpc3QubWVtX21hcC5tcCBobQogICAgcncgW+KGkCBoc10KICAgIGV4YWN0IHMuZm9ybXVsYV9mcmFnbWVudAogIGxldCBvcmlnaW5hbCA6PSBleHRyYWN0IGQgaGN1dCBoZnJhZwogIGhhdmUgcCA6IG9yaWdpbmFsLnRyYXZlcnNhbC50b0xpc3QuUGVybSAoc291cmNlcy5tYXAgU291cmNlT2NjdXJyZW5jZS5mb3JtdWxhKSA6PQogICAgTXVsdGlzZXQuY29lX2VxX2NvZS5tcCAob3JpZ2luYWwudHJhdmVyc2FsLmNvZV90b0xpc3QudHJhbnMgaEdhbW1hLnN5bW0pCiAgbGV0IGFsaWduZWQgOj0gQ29udGV4dEV4cGFuc2lvbi5hbGlnbgogICAgKHNvdXJjZXMubWFwIFNvdXJjZU9jY3VycmVuY2UuZm9ybXVsYSkgb3JpZ2luYWwuY29udGV4dCBwCiAgaGF2ZSBoYWxpZ25lZCA6IGFsaWduZWQudmFsaWQgOj0KICAgIChDb250ZXh0RXhwYW5zaW9uLmFsaWduX3ZhbGlkIChzb3VyY2VzLm1hcCBTb3VyY2VPY2N1cnJlbmNlLmZvcm11bGEpCiAgICAgIG9yaWdpbmFsLmNvbnRleHQgcCkubXByIG9yaWdpbmFsLnZhbGlkCiAgaGF2ZSBoY2xvc2VkIDog4oiAIEEg4oiIIHNvdXJjZXMubWFwIFNvdXJjZU9jY3VycmVuY2UuZm9ybXVsYSwgQS5mcmVlVmFyaWFibGVzID0g4oiFIDo9IGJ5CiAgICBpbnRybyBBIGhBCiAgICBvYnRhaW4g4p+ocywgXywgaHPin6kgOj0gTGlzdC5tZW1fbWFwLm1wIGhBCiAgICBydyBb4oaQIGhzXQogICAgZXhhY3Qgcy5mb3JtdWxhX2Nsb3NlZAogIGxldCBncm91bmRlZCA6PSBDb250ZXh0RXhwYW5zaW9uLmdyb3VuZENsb3NlZCB6ZXJvIGFsaWduZWQgaGNsb3NlZAogIGhhdmUgaGdyb3VuZCA6IGdyb3VuZGVkLkdyb3VuZCA6PQogICAgQ29udGV4dEV4cGFuc2lvbi5ncm91bmRDbG9zZWRfZ3JvdW5kIHplcm8gYWxpZ25lZCBoY2xvc2VkCiAgaGF2ZSBodmFsaWQgOiBncm91bmRlZC52YWxpZCA6PQogICAgQ29udGV4dEV4cGFuc2lvbi5ncm91bmRDbG9zZWRfdmFsaWQgemVybyBhbGlnbmVkIGhjbG9zZWQgaGFsaWduZWQKICBleGFjdCDin6hjb2xsZWN0T2NjdXJyZW5jZUZhbWlseSAwIHNvdXJjZXMgZ3JvdW5kZWQgaGdyb3VuZCwKICAgIGNvbGxlY3RPY2N1cnJlbmNlRmFtaWx5X3ZhbGlkIDAgc291cmNlcyBncm91bmRlZCBoZ3JvdW5kIGh2YWxpZOKfqQoKZW5kIFBSQTI0My5IZXJicmFuZAo=', 'OccurrenceTupleAssemblyAudit.lean': 'bW9kdWxlCgpwdWJsaWMgaW1wb3J0IENoYW1waW9uLlBSQTI0My5Qcm9vZi5PY2N1cnJlbmNlVHVwbGVBc3NlbWJseQoKI2NoZWNrIFBSQTI0My5IZXJicmFuZC5RdWFudGlmaWVyRnJlZS5leGlzdGVudGlhbE9ubHkKI3ByaW50IGF4aW9tcyBQUkEyNDMuSGVyYnJhbmQuUXVhbnRpZmllckZyZWUuZXhpc3RlbnRpYWxPbmx5CiNjaGVjayBQUkEyNDMuSGVyYnJhbmQuZXhpc3RlbnRpYWxPbmx5X2V4c0Nsb3N1cmUKI3ByaW50IGF4aW9tcyBQUkEyNDMuSGVyYnJhbmQuZXhpc3RlbnRpYWxPbmx5X2V4c0Nsb3N1cmUKI2NoZWNrIFBSQTI0My5IZXJicmFuZC5leHNDbG9zdXJlX2ZyZWVWYXJpYWJsZXMKI3ByaW50IGF4aW9tcyBQUkEyNDMuSGVyYnJhbmQuZXhzQ2xvc3VyZV9mcmVlVmFyaWFibGVzCiNjaGVjayBQUkEyNDMuSGVyYnJhbmQuQ2xvc2VkU291cmNlTWF0cml4LmZvcm11bGFfZnJhZ21lbnQKI3ByaW50IGF4aW9tcyBQUkEyNDMuSGVyYnJhbmQuQ2xvc2VkU291cmNlTWF0cml4LmZvcm11bGFfZnJhZ21lbnQKI2NoZWNrIFBSQTI0My5IZXJicmFuZC5DbG9zZWRTb3VyY2VNYXRyaXguZm9ybXVsYV9jbG9zZWQKI3ByaW50IGF4aW9tcyBQUkEyNDMuSGVyYnJhbmQuQ2xvc2VkU291cmNlTWF0cml4LmZvcm11bGFfY2xvc2VkCiNjaGVjayBQUkEyNDMuSGVyYnJhbmQuU291cmNlT2NjdXJyZW5jZS5mb3JtdWxhX2ZyYWdtZW50CiNwcmludCBheGlvbXMgUFJBMjQzLkhlcmJyYW5kLlNvdXJjZU9jY3VycmVuY2UuZm9ybXVsYV9mcmFnbWVudAojY2hlY2sgUFJBMjQzLkhlcmJyYW5kLlNvdXJjZU9jY3VycmVuY2UuZm9ybXVsYV9jbG9zZWQKI3ByaW50IGF4aW9tcyBQUkEyNDMuSGVyYnJhbmQuU291cmNlT2NjdXJyZW5jZS5mb3JtdWxhX2Nsb3NlZAojY2hlY2sgUFJBMjQzLkhlcmJyYW5kLmNvbGxlY3RPY2N1cnJlbmNlRmFtaWx5CiNwcmludCBheGlvbXMgUFJBMjQzLkhlcmJyYW5kLmNvbGxlY3RPY2N1cnJlbmNlRmFtaWx5CiNjaGVjayBQUkEyNDMuSGVyYnJhbmQuY29sbGVjdE9jY3VycmVuY2VGYW1pbHlfaG9sZHMKI3ByaW50IGF4aW9tcyBQUkEyNDMuSGVyYnJhbmQuY29sbGVjdE9jY3VycmVuY2VGYW1pbHlfaG9sZHMKI2NoZWNrIFBSQTI0My5IZXJicmFuZC5jb2xsZWN0T2NjdXJyZW5jZUZhbWlseV92YWxpZAojcHJpbnQgYXhpb21zIFBSQTI0My5IZXJicmFuZC5jb2xsZWN0T2NjdXJyZW5jZUZhbWlseV92YWxpZAojY2hlY2sgUFJBMjQzLkhlcmJyYW5kLmV4dHJhY3RlZE9jY3VycmVuY2VUdXBsZXMKI3ByaW50IGF4aW9tcyBQUkEyNDMuSGVyYnJhbmQuZXh0cmFjdGVkT2NjdXJyZW5jZVR1cGxlcwo='}
HASHES={'Champion/PRA243/Proof/OccurrenceTupleAssembly.lean': '2e378138529f3af2c6ad3db248261b2fd96c1870e47cdd9158bb133d1b91f4b2', 'OccurrenceTupleAssemblyAudit.lean': 'fb8ceb7121b0e78d1d9b489acd87faf762ff09c642240414f2ef421f7a66d842'}

import base64
OUT=Path('C:/K215Proof/Champions20261113/next-lemmas69');OUT.mkdir(parents=True,exist_ok=True)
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
cache_sources=[
 ('Champion/PRA243/Proof/ClosedSourceIndices',Path('C:/K215Proof/Champions20261113/next-lemmas36'),'97e0cae0c75beed7de50ea64291a1917fd5a3286ca1779053d9c8c11a72e393e'),

 ('Champion/PRA243/Proof/IndexedTupleReading',Path('C:/K215Proof/Champions20261113/next-lemmas63'),'5d3a1e4ce68dc759d7e5227578ff40d81b345ee22ffc5bafde7b8820af804bec'),
 ('Champion/EFA303/Proof/NormalizationFreeVars',Path('C:/K215Proof/Champions20261113/next-lemmas65'),'17f4f116269357832c261318c60e2584a894fa60595e67a74a32a2b9d4b9b530'),

 ('Champion/EFA303/Proof/BoundNameNormalization',Path('C:/K215Proof/Champions20261113/next-lemmas63'),'dc1f03bfdfbc4d96f1265a7ff733eaa1a4158ca33d160bb84a1fc20b1bc220a3'),
 ('Champion/K214/Source/AXComplete',Path('C:/K215Proof/Champions20261113/next-lemmas63'),'70423c8e1f74565fddeab0026a5ddd5c460192ba28dae0001b34dfd099716d77'),

 ('Champion/K214/Source/AXHeads',Path('C:/K215Proof/Champions20261113/next-lemmas57'),'092172e382aaef7b38fab3f8fef649d7935f4e07244247ebb68d1720967d16c0'),
 ('Champion/EFA303/Proof/NamedContextCongruence',Path('C:/K215Proof/Champions20261113/next-lemmas55'),'5bc056c52bfc8265c276d44e5655785734711de164ed49a7d13882ed56423789'),
 ('Champion/K214/Source/AXRho8',Path('C:/K215Proof/Champions20261113/next-lemmas55'),'666f7ecd0752daee4fbf2d7551e69bae4e96991d1800e7c84f75cd853d853ebd'),
 ('Champion/PRA243/Proof/IndexedTupleLeaves',Path('C:/K215Proof/Champions20261113/next-lemmas56'),'943271f53ae8270f48e6c94262d47a69931080cc626ee78b6e1163bd8e3d4097'),

 ('Champion/EFA303/Proof/NamedAlpha',Path('C:/K215Proof/Champions20261113/next-lemmas54'),'7fd7c32819392009a56046800f896b7069bbae9074e6674a96ce349c8ac4ed3c'),
 ('Champion/K214/Source/AXPrelude',Path('C:/K215Proof/Champions20261113/next-lemmas54'),'b73fce33d4bb957a26c59715e2261a83ac6e5a9a266636141824daca2abdddaf'),
 ('Champion/PRA243/Proof/ClosedTupleComposition',Path('C:/K215Proof/Champions20261113/next-lemmas54'),'8e7cfd3c9713ce7fcbb6b971654e32389df8e18e5aa99b47e64dd4bef6e6906e'),

 ('Champion/PRA243/Proof/ClosedWitnessInstance',Path('C:/K215Proof/Champions20261113/next-lemmas50'),'dff72e7c3228f368df5752557d8f2f3823caa293ddd870a78198769913ed20e4'),
 ('Champion/K214/Source/Head5',Path('C:/K215Proof/Champions20261113/next-lemmas50'),'0b9fcd29bb30078e6adef4af27789fe4362fba143fc5dd1dc8773ac9393f25a8'),
 ('Champion/EFA303/Proof/FormulaRenamingInverse',Path('C:/K215Proof/Champions20261113/next-lemmas50'),'fa33104a29ce837a3137d28d4187ded2441e38f5d8142222da7fc53b0c5f9a5f'),
 ('Champion/K214/Semantic/NumericShift',Path('C:/K215Proof/Champions20261113/next-lemmas37'),'85326ffd59144e65595ed6c9a00c7b6a2c4c36e3570039f40143000b37a4c2db'),
 ('Champion/PRA243/Proof/QfRigidity',Path('C:/K215Proof/Champions20261113/next-lemmas37'),'c561d3bb86583d5234ba8e59b9a2d5a6c6d97d39f021ad6bb1c65c023f9f2e62'),
 ('Champion/K214/Semantic/NativeHead5',Path('C:/K215Proof/Champions20261113/next-lemmas40'),'055f2d32076075dc3c5b68e38f223d11597b666ed605ea5e33f441b429b181df'),
 ('Champion/EFA303/Proof/FreshTermRenaming',Path('C:/K215Proof/Champions20261113/next-lemmas41'),'59f70d8269ddf8d045f1a08353a7b1ba78d0a8c94b89de387d7210c6d8f11227'),
 ('Champion/K214/Source/Program',Path('C:/K215Proof/Champions20261113/next-lemmas44'),'260290b7d67b98b8cf738c3a935c78af1c973d841e74ef56510f619ce63f4643'),
 ('Champion/K214/Source/Head5Prefix',Path('C:/K215Proof/Champions20261113/next-lemmas44'),'b02e1c90597ee039072341f0f1e175f325ba12838e2875edb007e77859065150'),
 ('Champion/EFA303/Proof/FreshFormulaSubstitution',Path('C:/K215Proof/Champions20261113/next-lemmas44'),'8b2f90dde873ee40ddf83a245cc2c585f36e31d4e0be793952c961e51de857b9'),
 ('Champion/K214/Source/Head5Equality',Path('C:/K215Proof/Champions20261113/next-lemmas47'),'1e8f1bbf5a71bb7e21a79c6ea9c5ae077ad7c6e634a426476a138261aa566e84'),
 ('Champion/EFA303/Proof/FormulaRenamingFreshness',Path('C:/K215Proof/Champions20261113/next-lemmas47'),'21286a08875cdd1ec34033172f1cfbaf9792a8c1b669fb7f6e4f029ca5686460'),
 ('Champion/PRA243/Proof/LastSlotSubstitution',Path('C:/K215Proof/Champions20261113/next-lemmas45'),'26e6372fb3d38aca9e8bb3a99fa4c5157b1dcb20eac62d438e6fdecaf1b3077b'),
 ('Champion/PRA243/Proof/PrefixRewriting', Path('C:/K215Proof/Champions20261113/next-lemmas41'), '24054e755c15f7108be116486b550fac312a48faa0c5ab69b86bc0740f84331a'),
 ('Champion/EFA303/Proof/NamedSubstitution',Path('C:/K215Proof/Champions20261113/next-lemmas40'),'49d9cbdfc70cdfca5deb604aec0d594f94ac9ae93b003b7e5ac4578ec0230293'),
 ('Champion/PRA243/Proof/ExistentialClosure',Path('C:/K215Proof/Champions20261113/next-lemmas38'),'655db1e9abf6b0bf85c14b84220ab8633b08600a91df530b2e7f09e948ad9573'),
 ('Champion/K214/Semantic/NumericEmitter',Path('C:/K215Proof/Champions20261113/next-lemmas34'),'b4ab08c5a61a57f05676b676565456df465e939cc7e9d6514a83f5086fddb363'),
 ('Champion/PRA243/Proof/ClosedGrounding',Path('C:/K215Proof/Champions20261113/next-lemmas33'),'504d2ef43f88292c89fdb35b2bab0553e33d299760e626e2a0a51973151ec0b3'),

 ('Champion/K214/Semantic/NumericSeed',Path('C:/K215Proof/Champions20261113/next-lemmas31'),'ede82198a0fc5d0c51d555705de06860bdc4bb26e1ec431dfe689740b1c3be43'),
 ('Champion/PRA243/Proof/ExpansionSubstitution',Path('C:/K215Proof/Champions20261113/next-lemmas31'),'c552e9dc705c72bcb362d1e0b585bde620fca10271072d7def2706941123dda2'),
 ('Champion/PRA243/Proof/CutFreeExtraction',Path('C:/K215Proof/Champions20261113/next-lemmas23'),'4a9cc46a359c7f5aeea2cee1e73c0b10a542aa9cdc9a614470a140406f2b9faa'),

 ('Champion/K214/Semantic/NumericDecode',Path('C:/K215Proof/Champions20261113/next-lemmas28'),'9dfc132e116f1d7223e43c30ab9bc5b8385f1ea154943ce13c7124adce95bc17'),
 ('Champion/EFA303/Proof/ZeroTestAddition',Path('C:/K215Proof/Champions20261113/next-lemmas29'),'8ca4fde7ea8b0f40c87be0c9caad09d99429434cedbc96ea3a1d87083c5bc69b'),

 ('Champion/PRA243/Proof/ReadingSubstitution',Path('C:/K215Proof/Champions20261113/next-lemmas27'),'aa04d493efc30f81837180fecf8e5909e7856558979d18e27548f4f520f78d40'),
 ('Champion/EFA303/Proof/BooleanCases',Path('C:/K215Proof/Champions20261113/next-lemmas27'),'f1231ad1552a7f45ec05c825b5662ea7ddc643719d963ca7594a2ab64928b541'),
 ('Champion/K214/Semantic/SafeSeedRepeated',Path('C:/K215Proof/Champions20261113/next-lemmas26'),'0e5a9626d12390e9526cacde164c3c025aafe78b7c2078b85119d688df1b1311'),
 ('Q218/Frame64SampleCoverage',Path('C:/K215Proof/Champions20261113/next-lemmas26'),'1c589408c56b1d223a2d7effd48a567e4f9e4c500773c8c07d91b4fb6c18028b'),
 ('Q218/Frame64ControlPacket',Path('C:/K215Proof/Champions20261113/next-lemmas26'),'83d3d8140a737a17fe2cf37eed500d38a17f122fcf40cd5360d250ff054ebcb6'),

 ('Champion/EFA303/Proof/ArithmeticBase',Path('C:/K215Proof/Champions20261113/next-lemmas25'),'80483d3a62afe99a5f5ba43f37c66865692835d73efcbc7b27e53cd8b8ab99fd'),
 ('Champion/K214/Semantic/SafeSeedSemantics',Path('C:/K215Proof/Champions20261113/next-lemmas24'),'8c2511bfe16f1494e4e0df1df63426c5070218fa2cf559b59a72bb74e4985ad3'),
 ('Q218/Frame64Sample', Path('C:/K215Proof/Champions20261113/next-lemmas24'), 'bef06914c2c0032afc4f533c4a26e0e1fcdbff531164881d57849a6469d08045'),
 ('Q218/PaddedFrame',Path('C:/K215Proof/Champions20261113/next-lemmas23'),'3350f046ca2516364e8cd90ee18661b4559878584d0655bf84b50174bd6d5914'),
 ('Q218/CheckCoverage64',Path('C:/K215Proof/Champions20261113/next-lemmas23'),'8e9959c414cbef5aaa210161323e8a883b84a5283bdb923aaedf4ca2a0a9f249'),

 ('Champion/K214/Semantic/SafeSeedEnvironment',Path('C:/K215Proof/Champions20261113/next-lemmas22'),'3390392e44f6bfdc94fc1ad462fac21daedd9d11946e0de289c863686652ad20'),

 ('Q218/Program',Path('C:/K215Proof/Champions20261113/next-lemmas21'),'1157bf1604ef8d07ce2ae3156a2afe7617b4af84e235444c79bcbe2a34b0a58b'),

 ('Champion/K214/Semantic/SafeSeedLogic',Path('C:/K215Proof/Champions20261113/next-lemmas21'),'68d5571d0d999372ed0d162aaeed2be6f6d795fa0b639a804b48d41fe857832d'),
 ('Champion/PRA243/Proof/SequentPropositionalRules',Path('C:/K215Proof/Champions20261113/next-lemmas21'),'43c91f63f6d7deebc2385d80ba8ae89aaf9e0c064a45735eef3163b7d9cabcfc'),

 ('Champion/EFA303/Proof/SumCongruence',Path('C:/K215Proof/Champions20261113/next-lemmas20'),'3170a0cf16f5ad0e754ef06a14ec2c978d0785f8adaa88564ee6b5ede2d9ae0e'),
 ('Champion/PRA243/Proof/SequentExpansion',Path('C:/K215Proof/Champions20261113/next-lemmas20'),'1f9bb66e664f4e544c6283aa504c99581e0564f602f57e1445812db58908b41e'),
 ('Q218/SourceSite28',Path('C:/K215Proof/Champions20261113/next-lemmas19'),'b19dab37f780e8abe5f26ba274d6417c1838a4801ce4ea695b8a691202d22278'),
 ('Q218/RuntimeContracts',Path('C:/K215Proof/Champions20261113/next-lemmas16'),'5a5f95285706899e9956734b3bf5a80688604a29e342e74c2cc57d8dd27e816b'),

 ('Champion/K214/Semantic/BusyBeaver/ZFC/KSeed222',Path('C:/K215Proof/Champions20261113/next-lemmas18'),'c94733867d949066b9c9a0951974b979f45ed7af5a95176520324c1d2a889526'),
 ('Champion/EFA303/Proof/Cartesian',Path('C:/K215Proof/Champions20261113/next-lemmas18'),'e8919224ddd6ed8db16ae0a5f0f9a86d88ac22b306044295f6c5f27620c8a950'),
 ('Champion/PRA243/Proof/TraversalAlignment',Path('C:/K215Proof/Champions20261113/next-lemmas18'),'a7c46578749ee22029b3dd178141c80e31603f3126303461d5ec7346f7e376d4'),
 ('Champion/PRA243/Proof/FragmentSubstitution',Path('C:/K215Proof/Champions20261113/next-lemmas16'),'db45a5f31c33e28302195a847e0cbf5d0233602257eefc249b2cbca95ea5ce3b'),
 ('Champion/PRA243/Proof/LocalExpansionRules',Path('C:/K215Proof/Champions20261113/next-lemmas14'),'5d6a162533b019db05fad521c86e9c4551c6ca6f03a523dc43274eef828e492f'),

 ('Champion/K214/Semantic/BusyBeaver/ZFC/KCode222',Path('C:/K215Proof/Champions20261113/next-lemmas16'),'1140b87e36f725bb8f84e6d2e59cfd76548e785f06037a36794ac0b4a6fe7cb1'),

 ('Champion/EFA303/Proof/BareIdentity',Path('C:/K215Proof/Champions20261113/next-lemmas5'),'10d6522b550f45a315d5efe172ce822007a65afd2712a002de66a8a26703d7a6'),

 ('Champion/K214/Semantic/BusyBeaver/ZFC/Code254',Path('C:/K215Proof/Champions20261113/next-lemmas14'),'9ba3e918831d58e484abb288b1478a0847c88dea69527fb4cef70013791fd7cc'),
 ('Champion/EFA303/Proof/IdentityTransport',Path('C:/K215Proof/Champions20261113/next-lemmas14'),'57f77624ec99653b71848d1a8e6beefddf5dfd1c6c11b1bc2019e3a6e0a2993a'),
 ('Q218/Table',Path('C:/K215Proof/Champions20261113/next-lemmas15'),'a00853be8cac15f4cabeec614c90794a22e0b0519ea0537d1f68604baa421824'),
 ('Champion/EFA303/Proof/HornRules',Path('C:/K215Proof/Champions20261113/next-lemmas10'),'9f384158c28a5aa54bca0a710f0235e9b0e5488cfac5353ba6acaa425a490921'),
 ('Champion/EFA303/Proof/IdentityAdapters',Path('C:/K215Proof/Champions20261113/next-lemmas7'),'f383454b4b7ee7164966bfde997be85bae89a0b1b7d720e5d0d946f1b938f74b'),
 ('Champion/PRA243/Proof/DefaultExpansion',Path('C:/K215Proof/Champions20261113/next-lemmas8'),'be9786b472c3f1c43133341a4e393ec2f0bbdfd1cfb00e936d16ecc648f8e06b'),

 ('Champion/K214/Semantic/BusyBeaver/ZFC/TarskiFalsity',Path('C:/K215Proof/Champions20261113/next-lemmas13'),'7ca2511cd972f35befa60938cb61a2f6a603efbeafecbb75bbc44524a9bcb072'),

 ('Champion/K214/Semantic/BusyBeaver/ZFC/Lukasiewicz',Path('C:/K215Proof/Champions20261113/next-lemmas12'),'68292d4c1d8683b6bc583315f00040388e45f4713976a0f4c1ad5d97f5389a99'),
 ('Champion/EFA303/Proof/FormulaIdentity',Path('C:/K215Proof/Champions20261113/next-lemmas12'),'af0d23a719f3e2832a978caa5a0bfb6ad42b6d8ba342a14dbf3bd8405bb1b1f1'),
 ('Champion/PRA243/Proof/OccurrenceAlignment',Path('C:/K215Proof/Champions20261113/next-lemmas12'),'85f6ccafd4ff2b666411cb6a813b917159366f1d105fb8eff9db1e12817bc3d0'),

 ('Champion/K214/Semantic/BusyBeaver/ZFC/TarskiComplete',Path('C:/K215Proof/Champions20261113/next-lemmas11'),'516b9e1b4080e87bc8771fb8c421070554c66fbb1483b06ec2d18081452cfc8e'),
 ('Champion/EFA303/Proof/RawIdentity',Path('C:/K215Proof/Champions20261113/next-lemmas11'),'b457511e0f640def59fe2728900222fbe83434b882e8e242c1260d1075c3257a'),

 ('Champion/K214/Semantic/BusyBeaver/ZFC/TarskiClean',Path('C:/K215Proof/Champions20261113/next-lemmas10'),'30eeadfb979bcb3214d31c5fa5e893ddc91dd0af27c2d057a871fbbd874a31c1'),

 ('Champion/K214/Semantic/BusyBeaver/ZFC/TarskiLeibniz',Path('C:/K215Proof/Champions20261113/next-lemmas8'),'0ad255d542389a2b4bbea68502e0d5d35ab6b30a7fb2b81c2e91fa6d6c209746'),

 ('Champion/K214/Semantic/BusyBeaver/ZFC/TarskiDerived',Path('C:/K215Proof/Champions20261113/next-lemmas6'),'23985d8eda7e29f7b4edc019f27a057ff03f8136862151316453d84728bff59d'),
 ('Champion/PRA243/Proof/ContextExpansion',Path('C:/K215Proof/Champions20261113/next-lemmas5'),'baeb40bc2d3dbb2235df66a64210f838917a589443ae5e6b5b520cd2d0ef3193'),
 ('Champion/K214/Semantic/BusyBeaver/ZFC/Kalmar',Path('C:/K215Proof/Champions20261113/next-lemmas5'),'9bf666afc1a2320fd04237d016607be1423e97f01e62b1902ce6fafe67aafd00'),
 ('Champion/K214/Semantic/BusyBeaver/ZFC/TarskiCalculus',Path('C:/K215Proof/Champions20261113/next-lemmas4'),'019ed884044ed7cb57a088cc36ce6ff62e02e618649693b30a6fed0fd2411033'),
 ('Champion/PRA243/Proof/FiniteExpansion',Path('C:/K215Proof/Champions20261113/next-lemmas4'),'e8b9912edb4b158a78b6490553c2b7d1ab8f5201c7c375324c395c95b843826d'),
 ('Champion/EFA303/Proof/HornErasure',Path('C:/K215Proof/Champions20261113/next-lemmas3'),'95d47e04b36f28344d04a0b2ece71063e5d8670fe6a2028a464872664729e7f6'),
 ('Champion/K214/Semantic/FirstOrder/Fol',Path('C:/K215Proof/Champions20261113/next-lemmas1'),'98e8997334f1f0d5b509b03b758058d3a5003277382dfa2f585938b2e20c1f22'),
 ('Champion/K214/Meaning',Path('C:/K215Proof/Champions20261113/final-layout'),'587857d18aac43823429ea6e69f7b4b6c807c5f7e2b45b6f1d2f009d0a679f56'),
 ('Champion/EFA303/Meaning',Path('C:/K215Proof/Champions20261113/final-layout'),'7c8d1171c84d1179f2846df73550b03c836ee1582586df1b7119fc709a756efe'),
 ('Champion/PRA243/Meaning',Path('C:/K215Proof/Champions20261113/final-layout'),'4a42a573f519c809de9b7aa8bdb347468ce1ea210786d155b5084101f7ca8fb2'),
]
staged=[]
for stem,base,expected in cache_sources:
 assert stem+'.lean' not in DATA, 'New module overlaps cached import'
 src=base/(stem+'.lean')
 assert hashlib.sha256(src.read_bytes()).hexdigest()==expected, str(src)
 assert (base/(stem+'.olean')).is_file(),stem
 for suffix in ['.lean','.olean','.olean.private','.olean.server','.ir','.ilean']:
  src=base/(stem+suffix)
  if src.is_file():
   dst=OUT/(stem+suffix);dst.parent.mkdir(parents=True,exist_ok=True)
   if dst.exists(): assert dst.read_bytes()==src.read_bytes()
   else: os.link(src,dst)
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
 print('CHECK_RESULT='+json.dumps({k:v for k,v in rec.items() if k!='log'}),flush=True)

import zlib
coverage_snapshots={}
for n in [51,52,53]:
 p=Path(f'C:/K215Proof/Champions20261113/next-lemmas{n}/state.json')
 if p.exists():coverage_snapshots[str(n)]=json.loads(p.read_bytes())
bundle=json.dumps({'results':results,'coverage_snapshots':coverage_snapshots,'freeDiskBytes':shutil.disk_usage(ROOT).free,'cachedImportBytes':sum(x['bytes'] for x in staged),'cacheStorage':'same-volume hardlinks to hash-checked accepted imports'}).encode()
(OUT/'full-results.json').write_bytes(bundle)
print('RESULTS_B64='+base64.b64encode(zlib.compress(bundle,9)).decode(),flush=True)
print('RAW_SHA256='+hashlib.sha256(bundle).hexdigest(),flush=True)
assert all(x['pass'] for x in results),'One or more Lean checks failed; inspect results.json'
