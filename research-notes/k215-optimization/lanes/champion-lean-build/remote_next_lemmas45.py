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

DATA={'Champion/PRA243/Proof/LastSlotSubstitution.lean': 'bW9kdWxlCgpwdWJsaWMgaW1wb3J0IENoYW1waW9uLlBSQTI0My5Qcm9vZi5QcmVmaXhSZXdyaXRpbmcKCi8tIQpUaGUgZXhhY3QgbGFzdC1zbG90IGFjdGlvbiBvZiB0aGUgdHdvLWNhc3QvcXBvdyBtYXAgZnJvbSBQcmVmaXhSZXdyaXRpbmcuCkFsbCBsb3dlciBib3VuZCB2YXJpYWJsZXMgYW5kIGFsbCBmcmVlIHZhcmlhYmxlcyBhcmUgZml4ZWQ7IHRoZSBmaW5hbCBib3VuZAp2YXJpYWJsZSBpcyByZXBsYWNlZCBieSB0aGUgYWN0dWFsIHdpdG5lc3MgbGlmdGVkIGZyb20gYXJpdHkgemVyby4KLS8KCkBbZXhwb3NlXSBwdWJsaWMgc2VjdGlvbgoKbmFtZXNwYWNlIFBSQTI0My5IZXJicmFuZAoKb3BlbiBGRkwuRmlyc3RPcmRlcgoKdmFyaWFibGUge0wgOiBMYW5ndWFnZX0KCi8tLSBMaWZ0IGFuIGFyaXR5LXplcm8gdGVybSB3aXRob3V0IGNoYW5naW5nIGFueSBmcmVlIHZhcmlhYmxlIG9yIGZ1bmN0aW9uIHN5bWJvbC4gLS8KZGVmIGxpZnRXaXRuZXNzIChrIDogTmF0KSAodCA6IFN5bnRhY3RpY1Rlcm0gTCkgOiBTeW50YWN0aWNTZW1pdGVybSBMIGsgOj0KICBSZXcubWFwIEZpbi5lbGltMCBpZCB0Cgp0aGVvcmVtIGxpZnRXaXRuZXNzX3plcm8gKHQgOiBTeW50YWN0aWNUZXJtIEwpIDogbGlmdFdpdG5lc3MgMCB0ID0gdCA6PSBieQogIGhhdmUgaCA6IChSZXcubWFwIEZpbi5lbGltMCBpZCA6IFJldyBMIE5hdCAwIE5hdCAwKSA9IFJldy5pZCA6PSBieQogICAgYXBwbHkgUmV3LmV4dAogICAgwrcgaW50cm8gaQogICAgICBleGFjdCBGaW4uZWxpbTAgaQogICAgwrcgaW50cm8geAogICAgICByZmwKICBleGFjdCAoUmV3LmV4dCcgaCB0KS50cmFucyAoUmV3LmlkX2FwcCB0KQoKdGhlb3JlbSBsaWZ0V2l0bmVzc19zdWNjIChrIDogTmF0KSAodCA6IFN5bnRhY3RpY1Rlcm0gTCkgOgogICAgbGlmdFdpdG5lc3MgKGsgKyAxKSB0ID0gUmV3LmJTaGlmdCAobGlmdFdpdG5lc3MgayB0KSA6PSBieQogIGhhdmUgaCA6CiAgICAgIChSZXcuYlNoaWZ0IDogUmV3IEwgTmF0IGsgTmF0IChrICsgMSkpLmNvbXAKICAgICAgICAoUmV3Lm1hcCBGaW4uZWxpbTAgaWQgOiBSZXcgTCBOYXQgMCBOYXQgaykgPQogICAgICAoUmV3Lm1hcCBGaW4uZWxpbTAgaWQgOiBSZXcgTCBOYXQgMCBOYXQgKGsgKyAxKSkgOj0gYnkKICAgIGFwcGx5IFJldy5leHQKICAgIMK3IGludHJvIGkKICAgICAgZXhhY3QgRmluLmVsaW0wIGkKICAgIMK3IGludHJvIHgKICAgICAgcmZsCiAgZXhhY3QgKFJldy5leHQnIGggdCkuc3ltbQoKLy0tIFRoZSBleGFjdCBjb21wb3NpdGUgbWFwIGFscmVhZHkgZXhwb3NlZCBieSB0aGUgY2hlY2tlZCBwcmVmaXggdGhlb3JlbS4gLS8KZGVmIHdpdG5lc3NNYXAgKGsgOiBOYXQpICh0IDogU3ludGFjdGljVGVybSBMKSA6IFJldyBMIE5hdCAoayArIDEpIE5hdCBrIDo9CiAgKFJldy5jYXN0IChOYXQuemVyb19hZGQgaykpLmNvbXAKICAgICgoKFJldy5zdWJzdCAoZnVuIF8gOiBGaW4gMSA9PiB0KSkucXBvdyBrKS5jb21wCiAgICAgIChSZXcuY2FzdCAoTmF0LmFkZF9jb21tIGsgMSkpKQoKdGhlb3JlbSB3aXRuZXNzTWFwX3plcm8gKHQgOiBTeW50YWN0aWNUZXJtIEwpIDoKICAgIHdpdG5lc3NNYXAgMCB0ID0gUmV3LnN1YnN0IChmdW4gXyA6IEZpbiAxID0+IHQpIDo9IGJ5CiAgc2ltcCBvbmx5IFt3aXRuZXNzTWFwLCBSZXcucXBvd196ZXJvLCBSZXcuY2FzdF9lcV9pZCwKICAgIFJldy5pZF9jb21wLCBSZXcuY29tcF9pZF0KCi8tLSBJbmNyZWFzaW5nIHRoZSBwcmVmaXggcHJvdGVjdHMgb25lIG1vcmUgYmluZGVyIGJ5IGV4YWN0bHkgdGhlIG9yaWdpbmFsIHEuIC0vCnRoZW9yZW0gd2l0bmVzc01hcF9zdWNjIChrIDogTmF0KSAodCA6IFN5bnRhY3RpY1Rlcm0gTCkgOgogICAgd2l0bmVzc01hcCAoayArIDEpIHQgPSAod2l0bmVzc01hcCBrIHQpLnEgOj0gYnkKICBzaW1wIG9ubHkgW3dpdG5lc3NNYXAsIFJldy5xcG93X3N1Y2MsIFJldy5xX2NvbXAsIFJldy5xX2Nhc3RdCgovLS0gRXZlcnkgb3JpZ2luYWwgYm91bmQgc2xvdCBzdHJpY3RseSBiZWxvdyB0aGUgbGFzdCBvbmUgaXMgZml4ZWQuIC0vCnRoZW9yZW0gd2l0bmVzc01hcF9sb3dlciAodCA6IFN5bnRhY3RpY1Rlcm0gTCkgKGsgOiBOYXQpIDoKICAgIOKIgCBpIDogRmluIGssCiAgICAgIHdpdG5lc3NNYXAgayB0IChTZW1pdGVybS5idmFyIGkuY2FzdFN1Y2MpID0gU2VtaXRlcm0uYnZhciBpIDo9IGJ5CiAgaW5kdWN0aW9uIGsgd2l0aAogIHwgemVybyA9PgogICAgICBpbnRybyBpCiAgICAgIGV4YWN0IEZpbi5lbGltMCBpCiAgfCBzdWNjIGsgaWggPT4KICAgICAgaW50cm8gaQogICAgICByZWZpbmUgRmluLmNhc2VzID9fIChmdW4gaiA9PiA/XykgaQogICAgICDCtyBjaGFuZ2Ugd2l0bmVzc01hcCAoayArIDEpIHQgKFNlbWl0ZXJtLmJ2YXIgKDAgOiBGaW4gKChrICsgMSkgKyAxKSkpID0KICAgICAgICAgIFNlbWl0ZXJtLmJ2YXIgKDAgOiBGaW4gKGsgKyAxKSkKICAgICAgICBydyBbd2l0bmVzc01hcF9zdWNjLCBSZXcucV9idmFyX3plcm9dCiAgICAgIMK3IGNoYW5nZSB3aXRuZXNzTWFwIChrICsgMSkgdCAoU2VtaXRlcm0uYnZhciBqLmNhc3RTdWNjLnN1Y2MpID0KICAgICAgICAgIFNlbWl0ZXJtLmJ2YXIgai5zdWNjCiAgICAgICAgcncgW3dpdG5lc3NNYXBfc3VjYywgUmV3LnFfYnZhcl9zdWNjLCBpaCBqLCBSZXcuYlNoaWZ0X2J2YXJdCgovLS0gVGhlIGZpbmFsIG9yaWdpbmFsIGJvdW5kIHNsb3QgcmVjZWl2ZXMgdGhlIGFjdHVhbCB3aXRuZXNzLCBsaWZ0ZWQgYnkgay4gLS8KdGhlb3JlbSB3aXRuZXNzTWFwX2xhc3QgKHQgOiBTeW50YWN0aWNUZXJtIEwpIChrIDogTmF0KSA6CiAgICB3aXRuZXNzTWFwIGsgdCAoU2VtaXRlcm0uYnZhciAoRmluLmxhc3QgaykpID0gbGlmdFdpdG5lc3MgayB0IDo9IGJ5CiAgaW5kdWN0aW9uIGsgd2l0aAogIHwgemVybyA9PgogICAgICBydyBbd2l0bmVzc01hcF96ZXJvLCBSZXcuc3Vic3RfYnZhciwgbGlmdFdpdG5lc3NfemVyb10KICB8IHN1Y2MgayBpaCA9PgogICAgICBjaGFuZ2Ugd2l0bmVzc01hcCAoayArIDEpIHQgKFNlbWl0ZXJtLmJ2YXIgKEZpbi5sYXN0IGspLnN1Y2MpID0KICAgICAgICBsaWZ0V2l0bmVzcyAoayArIDEpIHQKICAgICAgcncgW3dpdG5lc3NNYXBfc3VjYywgUmV3LnFfYnZhcl9zdWNjLCBpaCwgbGlmdFdpdG5lc3Nfc3VjY10KCi8tLSBObyBmcmVlIHZhcmlhYmxlIGlzIGNhcHR1cmVkIG9yIHN1YnN0aXR1dGVkIGJ5IHRoZSBvdXRlciB3aXRuZXNzIG1hcC4gLS8KdGhlb3JlbSB3aXRuZXNzTWFwX2Z2YXIgKHQgOiBTeW50YWN0aWNUZXJtIEwpIChrIDogTmF0KSAoeCA6IE5hdCkgOgogICAgd2l0bmVzc01hcCBrIHQgKFNlbWl0ZXJtLmZ2YXIgeCkgPSBTZW1pdGVybS5mdmFyIHggOj0gYnkKICBpbmR1Y3Rpb24gayB3aXRoCiAgfCB6ZXJvID0+IHJ3IFt3aXRuZXNzTWFwX3plcm8sIFJldy5zdWJzdF9mdmFyXQogIHwgc3VjYyBrIGloID0+IHJ3IFt3aXRuZXNzTWFwX3N1Y2MsIFJldy5xX2Z2YXIsIGloLCBSZXcuYlNoaWZ0X2Z2YXJdCgovLS0gU2ltdWx0YW5lb3VzIGJvdW5kIHN1YnN0aXR1dGlvbjogZml4ZWQgbG93ZXIgc2xvdHMsIHdpdG5lc3MgaW4gdGhlIGxhc3Qgc2xvdC4gLS8KZGVmIGxhc3RTbG90IChrIDogTmF0KSAodCA6IFN5bnRhY3RpY1Rlcm0gTCkgKGkgOiBGaW4gKGsgKyAxKSkgOgogICAgU3ludGFjdGljU2VtaXRlcm0gTCBrIDo9CiAgaWYgaCA6IGkudmFsIDwgayB0aGVuIFNlbWl0ZXJtLmJ2YXIg4p+oaS52YWwsIGjin6kgZWxzZSBsaWZ0V2l0bmVzcyBrIHQKCi8tLSBUaGUgY29tcGxldGUgUU1BUCBpZGVudGl0eSwgZm9yIGV2ZXJ5IHNvdXJjZSB0ZXJtIGFuZCBldmVyeSBhY3R1YWwgd2l0bmVzcy4gLS8KdGhlb3JlbSB3aXRuZXNzTWFwX2VxX3N1YnN0IChrIDogTmF0KSAodCA6IFN5bnRhY3RpY1Rlcm0gTCkgOgogICAgd2l0bmVzc01hcCBrIHQgPSBSZXcuc3Vic3QgKGxhc3RTbG90IGsgdCkgOj0gYnkKICBhcHBseSBSZXcuZXh0CiAgwrcgaW50cm8gaQogICAgcncgW1Jldy5zdWJzdF9idmFyXQogICAgYnlfY2FzZXMgaCA6IGkudmFsIDwgawogICAgwrcgcncgW2xhc3RTbG90LCBkaWZfcG9zIGhdCiAgICAgIGxldCBqIDogRmluIGsgOj0g4p+oaS52YWwsIGjin6kKICAgICAgaGF2ZSBoaSA6IGkgPSBqLmNhc3RTdWNjIDo9IEZpbi5leHQgcmZsCiAgICAgIGV4YWN0IChjb25nckFyZyAoZnVuIGEgPT4gd2l0bmVzc01hcCBrIHQgKFNlbWl0ZXJtLmJ2YXIgYSkpIGhpKS50cmFucwogICAgICAgICh3aXRuZXNzTWFwX2xvd2VyIHQgayBqKQogICAgwrcgcncgW2xhc3RTbG90LCBkaWZfbmVnIGhdCiAgICAgIGhhdmUgaHYgOiBpLnZhbCA9IGsgOj0KICAgICAgICBOYXQubGVfYW50aXN5bW0gKE5hdC5sZV9vZl9sdF9zdWNjIGkuaXNMdCkgKE5hdC5sZV9vZl9ub3RfZ3QgaCkKICAgICAgaGF2ZSBoaSA6IGkgPSBGaW4ubGFzdCBrIDo9IEZpbi5leHQgaHYKICAgICAgcncgW2hpXQogICAgICBleGFjdCB3aXRuZXNzTWFwX2xhc3QgdCBrCiAgwrcgaW50cm8geAogICAgcncgW1Jldy5zdWJzdF9mdmFyXQogICAgZXhhY3Qgd2l0bmVzc01hcF9mdmFyIHQgayB4CgovLS0gVGhlIGFjdHVhbCBzbWFsbGVyIG1hdHJpeCBpcyB0aGUgb3JpZ2luYWwgbWF0cml4IHVuZGVyIHRoaXMgc2ltdWx0YW5lb3VzIHN1YnN0aXR1dGlvbi4gLS8KdGhlb3JlbSBsaWZ0ZWRXaXRuZXNzTWF0cml4X2VxX3N1YnN0IHtrIDogTmF0fQogICAgKEEgOiBTZW1pcHJvcG9zaXRpb24gTCAoayArIDEpKSAodCA6IFN5bnRhY3RpY1Rlcm0gTCkgOgogICAgbGlmdGVkV2l0bmVzc01hdHJpeCBBIHQgPSBTZW1pZm9ybXVsYS5zdWJzdCBBIChsYXN0U2xvdCBrIHQpIDo9IGJ5CiAgY2FsYwogICAgbGlmdGVkV2l0bmVzc01hdHJpeCBBIHQgPSBTZW1pZm9ybXVsYS5yZXdBdXggKHdpdG5lc3NNYXAgayB0KSBBIDo9CiAgICAgIGxpZnRlZFdpdG5lc3NNYXRyaXhfZXFfcmV3cml0aW5nIEEgdAogICAgXyA9IFNlbWlmb3JtdWxhLnN1YnN0IEEgKGxhc3RTbG90IGsgdCkgOj0KICAgICAgY29uZ3JBcmcgKGZ1biByaG8gOiBSZXcgTCBOYXQgKGsgKyAxKSBOYXQgayA9PiBTZW1pZm9ybXVsYS5yZXdBdXggcmhvIEEpCiAgICAgICAgKHdpdG5lc3NNYXBfZXFfc3Vic3QgayB0KQoKLy0tIENvbnN1bWUgdGhlIGFjdHVhbCBvdXRlciB3aXRuZXNzLCByZXRhaW5pbmcgdGhlIG9yaWdpbmFsIG1hdHJpeCBhbmQgaXRzIGJvdW5kLXNsb3Qgb3JkZXIuIC0vCnRoZW9yZW0gaW5zdGFudGlhdGVfb3V0ZXJCb2R5X2VxX3N1YnN0X2Nsb3N1cmUge2sgOiBOYXR9CiAgICAoQSA6IFNlbWlwcm9wb3NpdGlvbiBMIChrICsgMSkpICh0IDogU3ludGFjdGljVGVybSBMKSA6CiAgICBpbnN0YW50aWF0ZSAob3V0ZXJCb2R5IEEpIHQgPSBleHNDbG9zdXJlIChTZW1pZm9ybXVsYS5zdWJzdCBBIChsYXN0U2xvdCBrIHQpKSA6PQogIChpbnN0YW50aWF0ZV9vdXRlckJvZHlfZXFfY2xvc3VyZSBBIHQpLnRyYW5zCiAgICAoY29uZ3JBcmcgKGZ1biBCIDogU2VtaXByb3Bvc2l0aW9uIEwgayA9PiBleHNDbG9zdXJlIEIpCiAgICAgIChsaWZ0ZWRXaXRuZXNzTWF0cml4X2VxX3N1YnN0IEEgdCkpCgplbmQgUFJBMjQzLkhlcmJyYW5kCg==', 'LastSlotSubstitutionAudit.lean': 'bW9kdWxlCgppbXBvcnQgQ2hhbXBpb24uUFJBMjQzLlByb29mLkxhc3RTbG90U3Vic3RpdHV0aW9uCgojY2hlY2sgUFJBMjQzLkhlcmJyYW5kLmxpZnRXaXRuZXNzX3plcm8KI2NoZWNrIFBSQTI0My5IZXJicmFuZC5saWZ0V2l0bmVzc19zdWNjCiNjaGVjayBQUkEyNDMuSGVyYnJhbmQud2l0bmVzc01hcF96ZXJvCiNjaGVjayBQUkEyNDMuSGVyYnJhbmQud2l0bmVzc01hcF9zdWNjCiNjaGVjayBQUkEyNDMuSGVyYnJhbmQud2l0bmVzc01hcF9sb3dlcgojY2hlY2sgUFJBMjQzLkhlcmJyYW5kLndpdG5lc3NNYXBfbGFzdAojY2hlY2sgUFJBMjQzLkhlcmJyYW5kLndpdG5lc3NNYXBfZnZhcgojY2hlY2sgUFJBMjQzLkhlcmJyYW5kLndpdG5lc3NNYXBfZXFfc3Vic3QKI2NoZWNrIFBSQTI0My5IZXJicmFuZC5saWZ0ZWRXaXRuZXNzTWF0cml4X2VxX3N1YnN0CiNjaGVjayBQUkEyNDMuSGVyYnJhbmQuaW5zdGFudGlhdGVfb3V0ZXJCb2R5X2VxX3N1YnN0X2Nsb3N1cmUKCiNwcmludCBheGlvbXMgUFJBMjQzLkhlcmJyYW5kLmxpZnRXaXRuZXNzX3plcm8KI3ByaW50IGF4aW9tcyBQUkEyNDMuSGVyYnJhbmQubGlmdFdpdG5lc3Nfc3VjYwojcHJpbnQgYXhpb21zIFBSQTI0My5IZXJicmFuZC53aXRuZXNzTWFwX3plcm8KI3ByaW50IGF4aW9tcyBQUkEyNDMuSGVyYnJhbmQud2l0bmVzc01hcF9zdWNjCiNwcmludCBheGlvbXMgUFJBMjQzLkhlcmJyYW5kLndpdG5lc3NNYXBfbG93ZXIKI3ByaW50IGF4aW9tcyBQUkEyNDMuSGVyYnJhbmQud2l0bmVzc01hcF9sYXN0CiNwcmludCBheGlvbXMgUFJBMjQzLkhlcmJyYW5kLndpdG5lc3NNYXBfZnZhcgojcHJpbnQgYXhpb21zIFBSQTI0My5IZXJicmFuZC53aXRuZXNzTWFwX2VxX3N1YnN0CiNwcmludCBheGlvbXMgUFJBMjQzLkhlcmJyYW5kLmxpZnRlZFdpdG5lc3NNYXRyaXhfZXFfc3Vic3QKI3ByaW50IGF4aW9tcyBQUkEyNDMuSGVyYnJhbmQuaW5zdGFudGlhdGVfb3V0ZXJCb2R5X2VxX3N1YnN0X2Nsb3N1cmUK'}
HASHES={'Champion/PRA243/Proof/LastSlotSubstitution.lean': '26e6372fb3d38aca9e8bb3a99fa4c5157b1dcb20eac62d438e6fdecaf1b3077b', 'LastSlotSubstitutionAudit.lean': '385c7dd3e4098e427473125323f26da75d44049ef06c978b8af14a5378eadc7a'}

import base64
OUT=Path('C:/K215Proof/Champions20261113/next-lemmas45');OUT.mkdir(parents=True,exist_ok=True)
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
 print('CHECK_RESULT='+json.dumps({k:v for k,v in rec.items() if k!='log'}),flush=True)

import zlib
qfull=Path('C:/K215Proof/Champions20261113/next-lemmas34/full-results.json').read_bytes()
assert hashlib.sha256(qfull).hexdigest()=='b16ea13ecd17a6d13f42fbdce2d03460a8363dfa16a4b051fb64bbbb8ffd599b'
qpacked=base64.b64encode(zlib.compress(qfull,9)).decode()
info={'path':'next-lemmas34/full-results.json','sha256':hashlib.sha256(qfull).hexdigest(),'bytes':len(qfull),'packed_base64_chars':len(qpacked)}
if len(qpacked)<14000: info['data_base64_zlib']=qpacked
bundle=json.dumps({'results':results,'full34':info}).encode()
(OUT/'full-results.json').write_bytes(bundle)
print('RESULTS_B64='+base64.b64encode(zlib.compress(bundle,9)).decode(),flush=True)
print('RAW_SHA256='+hashlib.sha256(bundle).hexdigest(),flush=True)
assert all(x['pass'] for x in results),'One or more Lean checks failed; inspect results.json'
