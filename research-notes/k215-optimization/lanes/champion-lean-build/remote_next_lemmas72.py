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

DATA={'Champion/PRA243/Proof/PositiveTupleInstances.lean': 'bW9kdWxlCgpwdWJsaWMgaW1wb3J0IENoYW1waW9uLlBSQTI0My5Qcm9vZi5JbmRleGVkVHVwbGVSZWFkaW5nCgovLSEKUG9zaXRpdmUgb3JpZ2luYWwgaW5zdGFuY2VzIG9mIHRoZSBhY3R1YWwgbmVnYXRpdmUtbWF0cml4IHR1cGxlIGxlYXZlcy4KVGhlIHRyYW5zZm9ybWF0aW9uIHByZXNlcnZlcyB0aGUgZXhhY3Qgc291cmNlIGluZGV4IGFuZCBjbG9zZWQgdHVwbGUuCkJvb2xlYW4gY29tcGxlbWVudCBhbmQgZmluaXRlIGNvbmp1bmN0aW9uIGFyZSBwcm92ZWQgYXQgb25lIHVuY2hhbmdlZAp2YWx1YXRpb24gb2YgdGhlIG9yaWdpbmFsIGF0b21zOyBubyBIb3JuIGludGVycHJldGF0aW9uIGlzIGFzc3VtZWQuCi0vCgpAW2V4cG9zZV0gcHVibGljIHNlY3Rpb24KCm5hbWVzcGFjZSBQUkEyNDMuSGVyYnJhbmQKCm9wZW4gRkZMLkZpcnN0T3JkZXIKCnZhcmlhYmxlIHtMIDogTGFuZ3VhZ2V9CgpuYW1lc3BhY2UgUWZGb3JtdWxhCgovLS0gTk5GIGNvbXBsZW1lbnQgb2YgYSBmaW5pdGUgcmVhZGluZywgcmV0YWluaW5nIGV2ZXJ5IG9yaWdpbmFsIGF0b20gYW5kIHRlcm0uIC0vCmRlZiBuZWcgOiBRZkZvcm11bGEgTCDihpIgUWZGb3JtdWxhIEwKICB8IC52ZXJ1bSA9PiAuZmFsc3VtCiAgfCAuZmFsc3VtID0+IC52ZXJ1bQogIHwgLnJlbCByIHRzID0+IC5ucmVsIHIgdHMKICB8IC5ucmVsIHIgdHMgPT4gLnJlbCByIHRzCiAgfCAuYW5kIEEgQiA9PiAub3IgKG5lZyBBKSAobmVnIEIpCiAgfCAub3IgQSBCID0+IC5hbmQgKG5lZyBBKSAobmVnIEIpCgovLS0gVGhpcyBmaW5pdGUgY29tcGxlbWVudCBpcyBsaXRlcmFsIG5lZ2F0aW9uIGluIHRoZSBvcmlnaW5hbCBmb3JtdWxhIHN5bnRheC4gLS8KdGhlb3JlbSBuZWdfdG9Gb3JtdWxhIChBIDogUWZGb3JtdWxhIEwpIDoKICAgIEEubmVnLnRvRm9ybXVsYSA9IFNlbWlmb3JtdWxhLm5lZyBBLnRvRm9ybXVsYSA6PSBieQogIGluZHVjdGlvbiBBIHdpdGgKICB8IHZlcnVtID0+IHJmbAogIHwgZmFsc3VtID0+IHJmbAogIHwgcmVsIHIgdHMgPT4gcmZsCiAgfCBucmVsIHIgdHMgPT4gcmZsCiAgfCBhbmQgQSBCIGloQSBpaEIgPT4gZXhhY3QgY29uZ3IgKGNvbmdyQXJnIFNlbWlmb3JtdWxhLm9yIGloQSkgaWhCCiAgfCBvciBBIEIgaWhBIGloQiA9PiBleGFjdCBjb25nciAoY29uZ3JBcmcgU2VtaWZvcm11bGEuYW5kIGloQSkgaWhCCgovLS0gRGVjaWRlIHRoZSBhY3R1YWwgZmluaXRlIHJlYWRpbmcgZnJvbSB0aGUgc3VwcGxpZWQgQm9vbGVhbiBhdG9tIHZhbHVhdGlvbi4gLS8KZGVmIGhvbGRzRGVjaWRhYmxlICh2IDogQXRvbVZhbHVhdGlvbiBMKSAoQSA6IFFmRm9ybXVsYSBMKSA6CiAgICBEZWNpZGFibGUgKEEuaG9sZHMgdikgOj0KICBtYXRjaCBBIHdpdGgKICB8IC52ZXJ1bSA9PiBpc1RydWUgVHJ1ZS5pbnRybwogIHwgLmZhbHN1bSA9PiBpc0ZhbHNlIGlkCiAgfCAucmVsIF8gXyA9PiBpbmZlckluc3RhbmNlCiAgfCAubnJlbCBfIF8gPT4gaW5mZXJJbnN0YW5jZQogIHwgLmFuZCBBIEIgPT4KICAgICAgbGV0SSA6PSBob2xkc0RlY2lkYWJsZSB2IEEKICAgICAgbGV0SSA6PSBob2xkc0RlY2lkYWJsZSB2IEIKICAgICAgaW5mZXJJbnN0YW5jZQogIHwgLm9yIEEgQiA9PgogICAgICBsZXRJIDo9IGhvbGRzRGVjaWRhYmxlIHYgQQogICAgICBsZXRJIDo9IGhvbGRzRGVjaWRhYmxlIHYgQgogICAgICBpbmZlckluc3RhbmNlCnRlcm1pbmF0aW9uX2J5IHN0cnVjdHVyYWwgQQoKLy0tIEZpbml0ZSBOTkYgY29tcGxlbWVudCBoYXMgdGhlIG9wcG9zaXRlIHRydXRoIHZhbHVlIGF0IHRoZSBzYW1lIHZhbHVhdGlvbi4gLS8KdGhlb3JlbSBuZWdfaG9sZHMgKHYgOiBBdG9tVmFsdWF0aW9uIEwpIChBIDogUWZGb3JtdWxhIEwpIDoKICAgIEEubmVnLmhvbGRzIHYg4oaUIMKsIEEuaG9sZHMgdiA6PSBieQogIGluZHVjdGlvbiBBIHdpdGgKICB8IHZlcnVtID0+IGV4YWN0IOKfqEZhbHNlLmVsaW0sIGZ1biBoID0+IGggVHJ1ZS5pbnRyb+KfqQogIHwgZmFsc3VtID0+IGV4YWN0IOKfqGZ1biBfIGggPT4gaCwgZnVuIF8gPT4gVHJ1ZS5pbnRyb+KfqQogIHwgcmVsIHIgdHMgPT4KICAgICAgY2hhbmdlICh2IF8gciB0cyA9IGZhbHNlKSDihpQgwqwgKHYgXyByIHRzID0gdHJ1ZSkKICAgICAgY2FzZXMgdiBfIHIgdHMgPDs+IGRlY2lkZQogIHwgbnJlbCByIHRzID0+CiAgICAgIGNoYW5nZSAodiBfIHIgdHMgPSB0cnVlKSDihpQgwqwgKHYgXyByIHRzID0gZmFsc2UpCiAgICAgIGNhc2VzIHYgXyByIHRzIDw7PiBkZWNpZGUKICB8IGFuZCBBIEIgaWhBIGloQiA9PgogICAgICBjaGFuZ2UgKEEubmVnLmhvbGRzIHYg4oioIEIubmVnLmhvbGRzIHYpIOKGlCDCrCAoQS5ob2xkcyB2IOKIpyBCLmhvbGRzIHYpCiAgICAgIGNvbnN0cnVjdG9yCiAgICAgIMK3IGludHJvIGggaGFiCiAgICAgICAgZXhhY3QgaC5lbGltIChmdW4gaGEgPT4gaWhBLm1wIGhhIGhhYi4xKSAoZnVuIGhiID0+IGloQi5tcCBoYiBoYWIuMikKICAgICAgwrcgaW50cm8gaAogICAgICAgIGxldEkgOj0gaG9sZHNEZWNpZGFibGUgdiBBCiAgICAgICAgYnlfY2FzZXMgaGEgOiBBLmhvbGRzIHYKICAgICAgICDCtyBleGFjdCBPci5pbnIgKGloQi5tcHIgKGZ1biBoYiA9PiBoIOKfqGhhLCBoYuKfqSkpCiAgICAgICAgwrcgZXhhY3QgT3IuaW5sIChpaEEubXByIGhhKQogIHwgb3IgQSBCIGloQSBpaEIgPT4KICAgICAgY2hhbmdlIChBLm5lZy5ob2xkcyB2IOKIpyBCLm5lZy5ob2xkcyB2KSDihpQgwqwgKEEuaG9sZHMgdiDiiKggQi5ob2xkcyB2KQogICAgICBjb25zdHJ1Y3RvcgogICAgICDCtyBpbnRybyBoIGhhYgogICAgICAgIGV4YWN0IGhhYi5lbGltIChpaEEubXAgaC4xKSAoaWhCLm1wIGguMikKICAgICAgwrcgaW50cm8gaAogICAgICAgIGV4YWN0IOKfqGloQS5tcHIgKGZ1biBoYSA9PiBoIChPci5pbmwgaGEpKSwKICAgICAgICAgIGloQi5tcHIgKGZ1biBoYiA9PiBoIChPci5pbnIgaGIpKeKfqQoKZW5kIFFmRm9ybXVsYQoKbmFtZXNwYWNlIFR1cGxlTGVhZgoKLy0tIEEgbmVnYXRpdmUtbWF0cml4IGxlYWYgaXMgbGl0ZXJhbGx5IHRoZSBuZWdhdGlvbiBvZiBpdHMgcG9zaXRpdmUgb3JpZ2luYWwgaW5zdGFuY2UuIC0vCnRoZW9yZW0gbmVnYXRpdmVfb3JpZ2luIHtqIGsgOiBOYXR9IHtBIDogU2VtaXNlbnRlbmNlIEwga30KICAgIChsZWFmIDogVHVwbGVMZWFmIEwgaiAoU2VtaWZvcm11bGEubmVnIEEpKSA6CiAgICBsZWFmLnJlYWRpbmcudG9Gb3JtdWxhID0KICAgICAgU2VtaWZvcm11bGEubmVnIChTZW1pZm9ybXVsYS5lbWIgKFNlbWlmb3JtdWxhLnN1YnN0IEEgbGVhZi50dXBsZSkpIDo9IGJ5CiAgY2FsYwogICAgbGVhZi5yZWFkaW5nLnRvRm9ybXVsYSA9CiAgICAgICAgKFNlbWlmb3JtdWxhLmVtYiAoU2VtaWZvcm11bGEuc3Vic3QgKFNlbWlmb3JtdWxhLm5lZyBBKSBsZWFmLnR1cGxlKSA6CiAgICAgICAgICBQcm9wb3NpdGlvbiBMKSA6PSBsZWFmLnByb3ZlbmFuY2UKICAgIF8gPSBTZW1pZm9ybXVsYS5lbWIgKFNlbWlmb3JtdWxhLm5lZyAoU2VtaWZvcm11bGEuc3Vic3QgQSBsZWFmLnR1cGxlKSkgOj0KICAgICAgY29uZ3JBcmcgKGZ1biBCIDogU2VudGVuY2UgTCA9PiAoU2VtaWZvcm11bGEuZW1iIEIgOiBQcm9wb3NpdGlvbiBMKSkKICAgICAgICAoU2VtaWZvcm11bGEucmV3QXV4X25lZyAoUmV3LnN1YnN0IGxlYWYudHVwbGUpIEEpCiAgICBfID0gU2VtaWZvcm11bGEubmVnIChTZW1pZm9ybXVsYS5lbWIgKFNlbWlmb3JtdWxhLnN1YnN0IEEgbGVhZi50dXBsZSkpIDo9CiAgICAgIFNlbWlmb3JtdWxhLnJld0F1eF9uZWcgKFJldy5lbWIgOiBSZXcgTCBFbXB0eSAwIE5hdCAwKQogICAgICAgIChTZW1pZm9ybXVsYS5zdWJzdCBBIGxlYWYudHVwbGUpCgovLS0KVGhlIHBvc2l0aXZlIG9yaWdpbmFsIGluc3RhbmNlLCB3aXRoIHRoZSBzYW1lIG9jY3VycmVuY2UgaW5kZXggYW5kIHR1cGxlLgpPbmx5IHRoZSBmaW5pdGUgcmVhZGluZyBjaGFuZ2VzOyBpdHMgbmV3IHByb3ZlbmFuY2UgaXMgcHJvdmVkIHN5bnRhY3RpY2FsbHkuCi0vCmRlZiBwb3NpdGl2ZSB7aiBrIDogTmF0fSB7QSA6IFNlbWlzZW50ZW5jZSBMIGt9CiAgICAobGVhZiA6IFR1cGxlTGVhZiBMIGogKFNlbWlmb3JtdWxhLm5lZyBBKSkgOiBUdXBsZUxlYWYgTCBqIEEgOj0gewogIHNvdXJjZUluZGV4IDo9IGxlYWYuc291cmNlSW5kZXgKICBzb3VyY2VJbmRleF9lcSA6PSBsZWFmLnNvdXJjZUluZGV4X2VxCiAgdHVwbGUgOj0gbGVhZi50dXBsZQogIHJlYWRpbmcgOj0gbGVhZi5yZWFkaW5nLm5lZwogIHByb3ZlbmFuY2UgOj0gYnkKICAgIGNhbGMKICAgICAgbGVhZi5yZWFkaW5nLm5lZy50b0Zvcm11bGEgPSBTZW1pZm9ybXVsYS5uZWcgbGVhZi5yZWFkaW5nLnRvRm9ybXVsYSA6PQogICAgICAgIFFmRm9ybXVsYS5uZWdfdG9Gb3JtdWxhIGxlYWYucmVhZGluZwogICAgICBfID0gU2VtaWZvcm11bGEubmVnCiAgICAgICAgICAoU2VtaWZvcm11bGEubmVnIChTZW1pZm9ybXVsYS5lbWIgKFNlbWlmb3JtdWxhLnN1YnN0IEEgbGVhZi50dXBsZSkpKSA6PQogICAgICAgIGNvbmdyQXJnIFNlbWlmb3JtdWxhLm5lZyAobmVnYXRpdmVfb3JpZ2luIGxlYWYpCiAgICAgIF8gPSBTZW1pZm9ybXVsYS5lbWIgKFNlbWlmb3JtdWxhLnN1YnN0IEEgbGVhZi50dXBsZSkgOj0KICAgICAgICBTZW1pZm9ybXVsYS5uZWdfbmVnIF8KfQoKdGhlb3JlbSBwb3NpdGl2ZV90dXBsZSB7aiBrIDogTmF0fSB7QSA6IFNlbWlzZW50ZW5jZSBMIGt9CiAgICAobGVhZiA6IFR1cGxlTGVhZiBMIGogKFNlbWlmb3JtdWxhLm5lZyBBKSkgOgogICAgbGVhZi5wb3NpdGl2ZS50dXBsZSA9IGxlYWYudHVwbGUgOj0gcmZsCgp0aGVvcmVtIHBvc2l0aXZlX3NvdXJjZUluZGV4IHtqIGsgOiBOYXR9IHtBIDogU2VtaXNlbnRlbmNlIEwga30KICAgIChsZWFmIDogVHVwbGVMZWFmIEwgaiAoU2VtaWZvcm11bGEubmVnIEEpKSA6CiAgICBsZWFmLnBvc2l0aXZlLnNvdXJjZUluZGV4ID0gbGVhZi5zb3VyY2VJbmRleCA6PSByZmwKCnRoZW9yZW0gcG9zaXRpdmVfaG9sZHMge2ogayA6IE5hdH0ge0EgOiBTZW1pc2VudGVuY2UgTCBrfQogICAgKGxlYWYgOiBUdXBsZUxlYWYgTCBqIChTZW1pZm9ybXVsYS5uZWcgQSkpICh2IDogQXRvbVZhbHVhdGlvbiBMKSA6CiAgICBsZWFmLnBvc2l0aXZlLnJlYWRpbmcuaG9sZHMgdiDihpQgwqwgbGVhZi5yZWFkaW5nLmhvbGRzIHYgOj0KICBRZkZvcm11bGEubmVnX2hvbGRzIHYgbGVhZi5yZWFkaW5nCgp0aGVvcmVtIG5lZ2F0aXZlX2hvbGRzX2lmZl9ub3RfcG9zaXRpdmUge2ogayA6IE5hdH0ge0EgOiBTZW1pc2VudGVuY2UgTCBrfQogICAgKGxlYWYgOiBUdXBsZUxlYWYgTCBqIChTZW1pZm9ybXVsYS5uZWcgQSkpICh2IDogQXRvbVZhbHVhdGlvbiBMKSA6CiAgICBsZWFmLnJlYWRpbmcuaG9sZHMgdiDihpQgwqwgbGVhZi5wb3NpdGl2ZS5yZWFkaW5nLmhvbGRzIHYgOj0gYnkKICBjb25zdHJ1Y3RvcgogIMK3IGludHJvIGhuIGhwCiAgICBleGFjdCAocG9zaXRpdmVfaG9sZHMgbGVhZiB2KS5tcCBocCBobgogIMK3IGludHJvIGgKICAgIGxldEkgOj0gUWZGb3JtdWxhLmhvbGRzRGVjaWRhYmxlIHYgbGVhZi5yZWFkaW5nCiAgICBieV9jYXNlcyBobiA6IGxlYWYucmVhZGluZy5ob2xkcyB2CiAgICDCtyBleGFjdCBobgogICAgwrcgZXhhY3QgRmFsc2UuZWxpbSAoaCAoKHBvc2l0aXZlX2hvbGRzIGxlYWYgdikubXByIGhuKSkKCi8tLSBDb25qb2luIHRoZSBjb3JyZXNwb25kaW5nIHBvc2l0aXZlIGluc3RhbmNlcyBpbiB0aGUgdW5jaGFuZ2VkIHR1cGxlLWxpc3Qgb3JkZXIuIC0vCmRlZiBhbGxQb3NpdGl2ZSB7aiBrIDogTmF0fSB7QSA6IFNlbWlzZW50ZW5jZSBMIGt9ICh2IDogQXRvbVZhbHVhdGlvbiBMKSA6CiAgICBMaXN0IChUdXBsZUxlYWYgTCBqIChTZW1pZm9ybXVsYS5uZWcgQSkpIOKGkiBQcm9wCiAgfCBbXSA9PiBUcnVlCiAgfCBsZWFmIDo6IHRhaWwgPT4gbGVhZi5wb3NpdGl2ZS5yZWFkaW5nLmhvbGRzIHYg4oinIGFsbFBvc2l0aXZlIHYgdGFpbAoKLy0tClRoZSBuZWdhdGl2ZSBkaXNqdW5jdGlvbiBhbmQgdGhlIGNvbmp1bmN0aW9uIG9mIGl0cyBhY3R1YWwgcG9zaXRpdmUgaW5zdGFuY2VzCmFyZSBjb21wbGVtZW50YXJ5LCBpbmNsdWRpbmcgdGhlIGVtcHR5IGxpc3QgYW5kIHJlcGVhdGVkIGlkZW50aWNhbCB0dXBsZXMuCi0vCnRoZW9yZW0gbGlzdEhvbGRzX2lmZl9ub3RfYWxsUG9zaXRpdmUge2ogayA6IE5hdH0ge0EgOiBTZW1pc2VudGVuY2UgTCBrfQogICAgKHYgOiBBdG9tVmFsdWF0aW9uIEwpIChsZWF2ZXMgOiBMaXN0IChUdXBsZUxlYWYgTCBqIChTZW1pZm9ybXVsYS5uZWcgQSkpKSA6CiAgICBsaXN0SG9sZHMgdiBsZWF2ZXMg4oaUIMKsIGFsbFBvc2l0aXZlIHYgbGVhdmVzIDo9IGJ5CiAgaW5kdWN0aW9uIGxlYXZlcyB3aXRoCiAgfCBuaWwgPT4gZXhhY3Qg4p+oRmFsc2UuZWxpbSwgZnVuIGggPT4gaCBUcnVlLmludHJv4p+pCiAgfCBjb25zIGxlYWYgdGFpbCBpaCA9PgogICAgICBjaGFuZ2UgKGxlYWYucmVhZGluZy5ob2xkcyB2IOKIqCBsaXN0SG9sZHMgdiB0YWlsKSDihpQKICAgICAgICDCrCAobGVhZi5wb3NpdGl2ZS5yZWFkaW5nLmhvbGRzIHYg4oinIGFsbFBvc2l0aXZlIHYgdGFpbCkKICAgICAgY29uc3RydWN0b3IKICAgICAgwrcgaW50cm8gaCBocAogICAgICAgIGV4YWN0IGguZWxpbQogICAgICAgICAgKGZ1biBoaCA9PiAobmVnYXRpdmVfaG9sZHNfaWZmX25vdF9wb3NpdGl2ZSBsZWFmIHYpLm1wIGhoIGhwLjEpCiAgICAgICAgICAoZnVuIGh0ID0+IGloLm1wIGh0IGhwLjIpCiAgICAgIMK3IGludHJvIGgKICAgICAgICBsZXRJIDo9IFFmRm9ybXVsYS5ob2xkc0RlY2lkYWJsZSB2IGxlYWYucG9zaXRpdmUucmVhZGluZwogICAgICAgIGJ5X2Nhc2VzIGhwIDogbGVhZi5wb3NpdGl2ZS5yZWFkaW5nLmhvbGRzIHYKICAgICAgICDCtyBleGFjdCBPci5pbnIgKGloLm1wciAoZnVuIGh0ID0+IGgg4p+oaHAsIGh04p+pKSkKICAgICAgICDCtyBleGFjdCBPci5pbmwgKChuZWdhdGl2ZV9ob2xkc19pZmZfbm90X3Bvc2l0aXZlIGxlYWYgdikubXByIGhwKQoKZW5kIFR1cGxlTGVhZgoKLy0tCkNvbnN1bWUgdGhlIGFjdHVhbCBhY2NlcHRlZCB0dXBsZSBleHRyYWN0b3IgZm9yIHRoZSBuZWdhdGl2ZSBvcmlnaW5hbCBtYXRyaXguCkV2ZXJ5IHBvc2l0aXZlIGluc3RhbmNlIHVzZXMgZXhhY3RseSB0aGUgcmV0dXJuZWQgb3JpZ2luYWwgdHVwbGUgYW5kIGluZGV4LgpObyB0cnV0aCBvcmFjbGUsIGxvd2VyIGV4dHJhY3RvciBvciBIb3JuLXJlZnV0YXRpb24gcHJlbWlzZSBpcyBzdXBwbGllZC4KLS8KdGhlb3JlbSB0dXBsZUxlYXZlc19ob2xkc19pZmZfbm90X2FsbFBvc2l0aXZlIHtrIDogTmF0fQogICAgKGogOiBOYXQpIChBIDogU2VtaXNlbnRlbmNlIEwgaykgKGhBIDogUXVhbnRpZmllckZyZWUgQSkKICAgIChlIDogRXhwYW5zaW9uIEwgKGV4c0Nsb3N1cmUgKFNlbWlmb3JtdWxhLmVtYiAoU2VtaWZvcm11bGEubmVnIEEpKSkpCiAgICAoaGUgOiBlLkdyb3VuZCkgKHYgOiBBdG9tVmFsdWF0aW9uIEwpIDoKICAgIGUuaG9sZHMgdiDihpQgwqwgVHVwbGVMZWFmLmFsbFBvc2l0aXZlIHYKICAgICAgKHR1cGxlTGVhdmVzIGsgaiAoU2VtaWZvcm11bGEubmVnIEEpIChRdWFudGlmaWVyRnJlZS5uZWcgQSBoQSkgZSBoZSkgOj0KICAodHVwbGVMZWF2ZXNfaG9sZHMgayBqIChTZW1pZm9ybXVsYS5uZWcgQSkgKFF1YW50aWZpZXJGcmVlLm5lZyBBIGhBKSBlIGhlIHYpLnN5bW0udHJhbnMKICAgIChUdXBsZUxlYWYubGlzdEhvbGRzX2lmZl9ub3RfYWxsUG9zaXRpdmUgdiBfKQoKZW5kIFBSQTI0My5IZXJicmFuZAo=', 'PositiveTupleInstancesAudit.lean': 'bW9kdWxlCgpwdWJsaWMgaW1wb3J0IENoYW1waW9uLlBSQTI0My5Qcm9vZi5Qb3NpdGl2ZVR1cGxlSW5zdGFuY2VzCgojY2hlY2sgQFBSQTI0My5IZXJicmFuZC5RZkZvcm11bGEubmVnX3RvRm9ybXVsYQojcHJpbnQgYXhpb21zIFBSQTI0My5IZXJicmFuZC5RZkZvcm11bGEubmVnX3RvRm9ybXVsYQojY2hlY2sgQFBSQTI0My5IZXJicmFuZC5RZkZvcm11bGEuaG9sZHNEZWNpZGFibGUKI3ByaW50IGF4aW9tcyBQUkEyNDMuSGVyYnJhbmQuUWZGb3JtdWxhLmhvbGRzRGVjaWRhYmxlCiNjaGVjayBAUFJBMjQzLkhlcmJyYW5kLlFmRm9ybXVsYS5uZWdfaG9sZHMKI3ByaW50IGF4aW9tcyBQUkEyNDMuSGVyYnJhbmQuUWZGb3JtdWxhLm5lZ19ob2xkcwojY2hlY2sgQFBSQTI0My5IZXJicmFuZC5UdXBsZUxlYWYubmVnYXRpdmVfb3JpZ2luCiNwcmludCBheGlvbXMgUFJBMjQzLkhlcmJyYW5kLlR1cGxlTGVhZi5uZWdhdGl2ZV9vcmlnaW4KI2NoZWNrIEBQUkEyNDMuSGVyYnJhbmQuVHVwbGVMZWFmLnBvc2l0aXZlCiNwcmludCBheGlvbXMgUFJBMjQzLkhlcmJyYW5kLlR1cGxlTGVhZi5wb3NpdGl2ZQojY2hlY2sgQFBSQTI0My5IZXJicmFuZC5UdXBsZUxlYWYucG9zaXRpdmVfdHVwbGUKI3ByaW50IGF4aW9tcyBQUkEyNDMuSGVyYnJhbmQuVHVwbGVMZWFmLnBvc2l0aXZlX3R1cGxlCiNjaGVjayBAUFJBMjQzLkhlcmJyYW5kLlR1cGxlTGVhZi5wb3NpdGl2ZV9zb3VyY2VJbmRleAojcHJpbnQgYXhpb21zIFBSQTI0My5IZXJicmFuZC5UdXBsZUxlYWYucG9zaXRpdmVfc291cmNlSW5kZXgKI2NoZWNrIEBQUkEyNDMuSGVyYnJhbmQuVHVwbGVMZWFmLnBvc2l0aXZlX2hvbGRzCiNwcmludCBheGlvbXMgUFJBMjQzLkhlcmJyYW5kLlR1cGxlTGVhZi5wb3NpdGl2ZV9ob2xkcwojY2hlY2sgQFBSQTI0My5IZXJicmFuZC5UdXBsZUxlYWYubmVnYXRpdmVfaG9sZHNfaWZmX25vdF9wb3NpdGl2ZQojcHJpbnQgYXhpb21zIFBSQTI0My5IZXJicmFuZC5UdXBsZUxlYWYubmVnYXRpdmVfaG9sZHNfaWZmX25vdF9wb3NpdGl2ZQojY2hlY2sgQFBSQTI0My5IZXJicmFuZC5UdXBsZUxlYWYuYWxsUG9zaXRpdmUKI3ByaW50IGF4aW9tcyBQUkEyNDMuSGVyYnJhbmQuVHVwbGVMZWFmLmFsbFBvc2l0aXZlCiNjaGVjayBAUFJBMjQzLkhlcmJyYW5kLlR1cGxlTGVhZi5saXN0SG9sZHNfaWZmX25vdF9hbGxQb3NpdGl2ZQojcHJpbnQgYXhpb21zIFBSQTI0My5IZXJicmFuZC5UdXBsZUxlYWYubGlzdEhvbGRzX2lmZl9ub3RfYWxsUG9zaXRpdmUKI2NoZWNrIEBQUkEyNDMuSGVyYnJhbmQudHVwbGVMZWF2ZXNfaG9sZHNfaWZmX25vdF9hbGxQb3NpdGl2ZQojcHJpbnQgYXhpb21zIFBSQTI0My5IZXJicmFuZC50dXBsZUxlYXZlc19ob2xkc19pZmZfbm90X2FsbFBvc2l0aXZlCg=='}
HASHES={'Champion/PRA243/Proof/PositiveTupleInstances.lean': 'e68457b9bdf81f90c904836342151b477ce2c29f0dc94942956e0a49093077cd', 'PositiveTupleInstancesAudit.lean': '5b5ba9b4c878357cf25ddb51b8d6ce3ce4d302c35c9f14fb8985b32bf524cc5a'}

import base64
OUT=Path('C:/K215Proof/Champions20261113/next-lemmas72');OUT.mkdir(parents=True,exist_ok=True)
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
 ('Champion/K214/Source/AXCommand',Path('C:/K215Proof/Champions20261113/next-lemmas65'),'659cc92b2cb62182bc4ef76100064628e39020874087edb04674b7e9d521c3c7'),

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
for n in [62,66,67]:
 p=Path(f'C:/K215Proof/Champions20261113/next-lemmas{n}/state.json')
 if p.exists():coverage_snapshots[str(n)]=json.loads(p.read_bytes())
bundle=json.dumps({'results':results,'coverage_snapshots':coverage_snapshots,'freeDiskBytes':shutil.disk_usage(ROOT).free,'cachedImportBytes':sum(x['bytes'] for x in staged),'cacheStorage':'same-volume hardlinks to hash-checked accepted imports'}).encode()
(OUT/'full-results.json').write_bytes(bundle)
print('RESULTS_B64='+base64.b64encode(zlib.compress(bundle,9)).decode(),flush=True)
print('RAW_SHA256='+hashlib.sha256(bundle).hexdigest(),flush=True)
assert all(x['pass'] for x in results),'One or more Lean checks failed; inspect results.json'
