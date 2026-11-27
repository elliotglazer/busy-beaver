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

DATA={'Champion/PRA243/Proof/ClosedSourceIndices.lean': 'bW9kdWxlCgpwdWJsaWMgaW1wb3J0IENoYW1waW9uLlBSQTI0My5Qcm9vZi5DbG9zZWRHcm91bmRpbmcKCi8tIQpHcm91bmRpbmcgcHJlc2VydmVzIHRoZSBleGFjdCBpbmRpY2VzIG9mIGNsb3NlZCBzb3VyY2UgZm9ybXVsYXMuIFRoZSBmaW5hbApjb25zdHJ1Y3Rpb24gY29uc3VtZXMgdGhlIGFjdHVhbCBMSyBleHRyYWN0aW9uIGFuZCByZXR1cm5zIGEgZ3JvdW5kLCB2YWxpZApjb250ZXh0IGF0IGl0cyBPUklHSU5BTCBvY2N1cnJlbmNlIGxpc3QsIHJlYWR5IGZvciBvcmlnaW5hbC1heGlvbSBwcm92ZW5hbmNlLgotLwoKQFtleHBvc2VdIHB1YmxpYyBzZWN0aW9uCgpuYW1lc3BhY2UgUFJBMjQzLkhlcmJyYW5kCgpvcGVuIEZGTC5GaXJzdE9yZGVyCgp2YXJpYWJsZSB7TCA6IExhbmd1YWdlfQoKLy0tIEFueSBmcmVlLXZhcmlhYmxlIHN1YnN0aXR1dGlvbiBmaXhlcyB0aGUgZXhhY3Qgc3ludGF4IG9mIGEgY2xvc2VkIHNvdXJjZSBmb3JtdWxhLiAtLwp0aGVvcmVtIGNsb3NlZF9mb3JtdWxhX2ZpeGVkIChzaWdtYSA6IE5hdCDihpIgU3ludGFjdGljVGVybSBMKQogICAgKEEgOiBQcm9wb3NpdGlvbiBMKSAoaGNsb3NlZCA6IEEuZnJlZVZhcmlhYmxlcyA9IOKIhSkgOgogICAgU2VtaWZvcm11bGEucmV3QXV4IChSZXcucmV3cml0ZSBzaWdtYSkgQSA9IEEgOj0gYnkKICBoYXZlIGhiIDog4oiAIGkgOiBGaW4gMCwgUmV3LnJld3JpdGUgc2lnbWEgKFNlbWl0ZXJtLmJ2YXIgaSkgPSBTZW1pdGVybS5idmFyIGkgOj0KICAgIGZ1biBpID0+IEZpbi5lbGltMCBpCiAgaGF2ZSBoZiA6IOKIgCB4LCBBLkZWYXI/IHgg4oaSCiAgICAgIFJldy5yZXdyaXRlIHNpZ21hIChTZW1pdGVybS5mdmFyIHgpID0gU2VtaXRlcm0uZnZhciB4IDo9IGJ5CiAgICBpbnRybyB4IGh4CiAgICBjaGFuZ2UgeCDiiIggQS5mcmVlVmFyaWFibGVzIGF0IGh4CiAgICBydyBbaGNsb3NlZF0gYXQgaHgKICAgIGV4YWN0IEZhbHNlLmVsaW0gKGJ5IHNpbXBhIHVzaW5nIGh4KQogIGhhdmUgaCA6PSBTZW1pZm9ybXVsYS5yZXdfZXFfc2VsZl9vZiAoz4kgOj0gUmV3LnJld3JpdGUgc2lnbWEpICjPhiA6PSBBKSBoYiBoZgogIGhhdmUgYXBwX2VxIChCIDogUHJvcG9zaXRpb24gTCkgOgogICAgICBSZXdyaXRpbmcuYXBwIChSZXcucmV3cml0ZSBzaWdtYSkgQiA9IFNlbWlmb3JtdWxhLnJld0F1eCAoUmV3LnJld3JpdGUgc2lnbWEpIEIgOj0gYnkKICAgIHJmbAogIHNpbXBhIG9ubHkgW2FwcF9lcV0gdXNpbmcgaAoKbmFtZXNwYWNlIEV4cGFuc2lvbgoKLy0tIEdyb3VuZCBhIGNsb3NlZC1zb3VyY2UgZXhwYW5zaW9uLCB0aGVuIHJldHVybiB0byBpdHMgaWRlbnRpY2FsIG9yaWdpbmFsIGZvcm11bGEgaW5kZXguIC0vCmRlZiBncm91bmRDbG9zZWQgKHplcm8gOiBDbG9zZWRUZXJtIEwpIHtBIDogUHJvcG9zaXRpb24gTH0gKGUgOiBFeHBhbnNpb24gTCBBKQogICAgKGhjbG9zZWQgOiBBLmZyZWVWYXJpYWJsZXMgPSDiiIUpIDogRXhwYW5zaW9uIEwgQSA6PQogIGNhc3QgKGNsb3NlZF9mb3JtdWxhX2ZpeGVkIChjbG9zZWRTdWJzdGl0dXRpb24gemVybykgQSBoY2xvc2VkKQogICAgKHN1YnN0RnJlZSAoY2xvc2VkU3Vic3RpdHV0aW9uIHplcm8pIGUpCgovLS0gUmV0dXJuaW5nIHRvIHRoZSBvcmlnaW5hbCBjbG9zZWQgaW5kZXggcmV0YWlucyBldmVyeSBncm91bmRlZCB3aXRuZXNzIGFuZCBhdG9tLiAtLwp0aGVvcmVtIGdyb3VuZENsb3NlZF9ncm91bmQgKHplcm8gOiBDbG9zZWRUZXJtIEwpIHtBIDogUHJvcG9zaXRpb24gTH0gKGUgOiBFeHBhbnNpb24gTCBBKQogICAgKGhjbG9zZWQgOiBBLmZyZWVWYXJpYWJsZXMgPSDiiIUpIDogR3JvdW5kIChncm91bmRDbG9zZWQgemVybyBlIGhjbG9zZWQpIDo9CiAgKGdyb3VuZF9jYXN0IF8gXykubXByIChzdWJzdENsb3NlZF9ncm91bmQgemVybyBlKQoKLy0tIE9yaWdpbmFsLWluZGV4IHRyYW5zcG9ydCBwcmVzZXJ2ZXMgdGhlIGV4YWN0IHB1bGxlZC1iYWNrIHZhbHVhdGlvbiBzZW1hbnRpY3MuIC0vCnRoZW9yZW0gZ3JvdW5kQ2xvc2VkX2hvbGRzICh6ZXJvIDogQ2xvc2VkVGVybSBMKSB7QSA6IFByb3Bvc2l0aW9uIEx9IChlIDogRXhwYW5zaW9uIEwgQSkKICAgIChoY2xvc2VkIDogQS5mcmVlVmFyaWFibGVzID0g4oiFKSAodiA6IEF0b21WYWx1YXRpb24gTCkgOgogICAgKGdyb3VuZENsb3NlZCB6ZXJvIGUgaGNsb3NlZCkuaG9sZHMgdiDihpQKICAgICAgZS5ob2xkcyAoQXRvbVZhbHVhdGlvbi5wdWxsYmFjayAoUmV3LnJld3JpdGUgKGNsb3NlZFN1YnN0aXR1dGlvbiB6ZXJvKSkgdikgOj0gYnkKICBjaGFuZ2UgKGNhc3QgXyAoc3Vic3RGcmVlIChjbG9zZWRTdWJzdGl0dXRpb24gemVybykgZSkpLnJlYWRpbmcuaG9sZHMgdiDihpQgXwogIHJ3IFtjYXN0X3JlYWRpbmddCiAgZXhhY3Qgc3Vic3RGcmVlX2hvbGRzIChjbG9zZWRTdWJzdGl0dXRpb24gemVybykgZSB2CgplbmQgRXhwYW5zaW9uCgpuYW1lc3BhY2UgQ29udGV4dEV4cGFuc2lvbgoKLy0tIEdyb3VuZCBldmVyeSBjbG9zZWQgc291cmNlIG9jY3VycmVuY2Ugd2hpbGUgcHJlc2VydmluZyB0aGUgZXhhY3Qgb3JpZ2luYWwgbGlzdCBpbmRleC4gLS8KZGVmIGdyb3VuZENsb3NlZCAoemVybyA6IENsb3NlZFRlcm0gTCkge3hzIDogTGlzdCAoUHJvcG9zaXRpb24gTCl9CiAgICAoZSA6IENvbnRleHRFeHBhbnNpb24gTCB4cykgOgogICAgKOKIgCBBIOKIiCB4cywgQS5mcmVlVmFyaWFibGVzID0g4oiFKSDihpIgQ29udGV4dEV4cGFuc2lvbiBMIHhzIDo9CiAgbWF0Y2ggZSB3aXRoCiAgfCAubmlsID0+IGZ1biBfID0+IC5uaWwKICB8IC5jb25zIGhlYWQgdGFpbCA9PiBmdW4gaCA9PgogICAgICAuY29ucyAoRXhwYW5zaW9uLmdyb3VuZENsb3NlZCB6ZXJvIGhlYWQgKGggXyBMaXN0Lm1lbV9jb25zX3NlbGYpKQogICAgICAgIChncm91bmRDbG9zZWQgemVybyB0YWlsIChmdW4gQSBoQSA9PiBoIEEgKExpc3QubWVtX2NvbnNfb2ZfbWVtIF8gaEEpKSkKdGVybWluYXRpb25fYnkgc3RydWN0dXJhbCBlCgovLS0gRXZlcnkgb3JpZ2luYWwgb2NjdXJyZW5jZSBjb250YWlucyBvbmx5IGNsb3NlZCB3aXRuZXNzZXMgYW5kIGF0b20gYXJndW1lbnRzLiAtLwp0aGVvcmVtIGdyb3VuZENsb3NlZF9ncm91bmQgKHplcm8gOiBDbG9zZWRUZXJtIEwpIHt4cyA6IExpc3QgKFByb3Bvc2l0aW9uIEwpfQogICAgKGUgOiBDb250ZXh0RXhwYW5zaW9uIEwgeHMpIChoIDog4oiAIEEg4oiIIHhzLCBBLmZyZWVWYXJpYWJsZXMgPSDiiIUpIDoKICAgIEdyb3VuZCAoZ3JvdW5kQ2xvc2VkIHplcm8gZSBoKSA6PSBieQogIGluZHVjdGlvbiBlIHdpdGgKICB8IG5pbCA9PiBleGFjdCBUcnVlLmludHJvCiAgfCBjb25zIGhlYWQgdGFpbCBpaCA9PgogICAgICBleGFjdCDin6hFeHBhbnNpb24uZ3JvdW5kQ2xvc2VkX2dyb3VuZCB6ZXJvIGhlYWQgKGggXyBMaXN0Lm1lbV9jb25zX3NlbGYpLAogICAgICAgIGloIChmdW4gQSBoQSA9PiBoIEEgKExpc3QubWVtX2NvbnNfb2ZfbWVtIF8gaEEpKeKfqQoKLy0tIEdyb3VuZGluZyBhdCBvcmlnaW5hbCBpbmRpY2VzIHVzZXMgb25lIGNvbW1vbiBhdG9tLXZhbHVhdGlvbiBwdWxsYmFjay4gLS8KdGhlb3JlbSBncm91bmRDbG9zZWRfaG9sZHMgKHplcm8gOiBDbG9zZWRUZXJtIEwpIHt4cyA6IExpc3QgKFByb3Bvc2l0aW9uIEwpfQogICAgKGUgOiBDb250ZXh0RXhwYW5zaW9uIEwgeHMpIChoIDog4oiAIEEg4oiIIHhzLCBBLmZyZWVWYXJpYWJsZXMgPSDiiIUpCiAgICAodiA6IEF0b21WYWx1YXRpb24gTCkgOgogICAgKGdyb3VuZENsb3NlZCB6ZXJvIGUgaCkuaG9sZHMgdiDihpQKICAgICAgZS5ob2xkcyAoQXRvbVZhbHVhdGlvbi5wdWxsYmFjayAoUmV3LnJld3JpdGUgKGNsb3NlZFN1YnN0aXR1dGlvbiB6ZXJvKSkgdikgOj0gYnkKICBpbmR1Y3Rpb24gZSB3aXRoCiAgfCBuaWwgPT4gcmZsCiAgfCBjb25zIGhlYWQgdGFpbCBpaCA9PgogICAgICBleGFjdCBvcl9jb25nciAoRXhwYW5zaW9uLmdyb3VuZENsb3NlZF9ob2xkcyB6ZXJvIGhlYWQgKGggXyBMaXN0Lm1lbV9jb25zX3NlbGYpIHYpCiAgICAgICAgKGloIChmdW4gQSBoQSA9PiBoIEEgKExpc3QubWVtX2NvbnNfb2ZfbWVtIF8gaEEpKSkKCi8tLSBWYWxpZGl0eSBpcyByZXRhaW5lZCBhdCB0aGUgc2FtZSBvcmlnaW5hbCBzb3VyY2UtZm9ybXVsYSBsaXN0LiAtLwp0aGVvcmVtIGdyb3VuZENsb3NlZF92YWxpZCAoemVybyA6IENsb3NlZFRlcm0gTCkge3hzIDogTGlzdCAoUHJvcG9zaXRpb24gTCl9CiAgICAoZSA6IENvbnRleHRFeHBhbnNpb24gTCB4cykgKGggOiDiiIAgQSDiiIggeHMsIEEuZnJlZVZhcmlhYmxlcyA9IOKIhSkKICAgIChoZSA6IGUudmFsaWQpIDogKGdyb3VuZENsb3NlZCB6ZXJvIGUgaCkudmFsaWQgOj0gYnkKICBpbnRybyB2CiAgZXhhY3QgKGdyb3VuZENsb3NlZF9ob2xkcyB6ZXJvIGUgaCB2KS5tcHIKICAgIChoZSAoQXRvbVZhbHVhdGlvbi5wdWxsYmFjayAoUmV3LnJld3JpdGUgKGNsb3NlZFN1YnN0aXR1dGlvbiB6ZXJvKSkgdikpCgplbmQgQ29udGV4dEV4cGFuc2lvbgoKLy0tCkdyb3VuZCB0aGUgYWN0dWFsIGV4dHJhY3RlZCBwcm9vZiBjb250ZXh0IGF0IGl0cyBleGFjdCBvcmlnaW5hbCBvY2N1cnJlbmNlIGxpc3QuCkNsb3NlZG5lc3MgaXMgYSBzeW50YWN0aWMgcHJvcGVydHkgb2YgdGhlIHN1cHBsaWVkIHNvdXJjZSBzZXF1ZW50LCBkaXNjaGFyZ2VkCmJ5IHRoZSBldmVudHVhbCBjbG9zZWQgdW5pdmVyc2FsLWF4aW9tIHJvb3RzOyBubyBleHRyYWN0aW9uIHJlc3VsdCBpcyBhc3N1bWVkLgotLwpkZWYgZ3JvdW5kRXh0cmFjdGVkT3JpZ2luYWwgW0wuRGVjaWRhYmxlRXFdICh6ZXJvIDogQ2xvc2VkVGVybSBMKQogICAge0dhbW1hIDogTEsuU2VxdWVudCBMfSAoZCA6IExLLkRlcml2YXRpb24gR2FtbWEpCiAgICAoaGN1dCA6IGQuSXNDdXRGcmVlKSAoaGZyYWcgOiBTZXF1ZW50RnJhZ21lbnQgR2FtbWEpCiAgICAoaGNsb3NlZCA6IOKIgCBBIOKIiCBHYW1tYSwgQS5mcmVlVmFyaWFibGVzID0g4oiFKSA6CiAgICB7ZSA6IENvbnRleHRFeHBhbnNpb24gTCAoZXh0cmFjdCBkIGhjdXQgaGZyYWcpLnRyYXZlcnNhbC50b0xpc3QgLy8KICAgICAgZS5Hcm91bmQg4oinIGUudmFsaWR9IDo9IGJ5CiAgbGV0IG9yaWdpbmFsIDo9IGV4dHJhY3QgZCBoY3V0IGhmcmFnCiAgaGF2ZSBobGlzdCA6IOKIgCBBIOKIiCBvcmlnaW5hbC50cmF2ZXJzYWwudG9MaXN0LCBBLmZyZWVWYXJpYWJsZXMgPSDiiIUgOj0gYnkKICAgIGludHJvIEEgaEEKICAgIGhhdmUgaG0gOiBBIOKIiCAob3JpZ2luYWwudHJhdmVyc2FsLnRvTGlzdCA6IE11bHRpc2V0IChQcm9wb3NpdGlvbiBMKSkgOj0KICAgICAgTXVsdGlzZXQubWVtX2NvZS5tcHIgaEEKICAgIHJ3IFtvcmlnaW5hbC50cmF2ZXJzYWwuY29lX3RvTGlzdF0gYXQgaG0KICAgIGV4YWN0IGhjbG9zZWQgQSBobQogIGV4YWN0IOKfqENvbnRleHRFeHBhbnNpb24uZ3JvdW5kQ2xvc2VkIHplcm8gb3JpZ2luYWwuY29udGV4dCBobGlzdCwKICAgIENvbnRleHRFeHBhbnNpb24uZ3JvdW5kQ2xvc2VkX2dyb3VuZCB6ZXJvIG9yaWdpbmFsLmNvbnRleHQgaGxpc3QsCiAgICBDb250ZXh0RXhwYW5zaW9uLmdyb3VuZENsb3NlZF92YWxpZCB6ZXJvIG9yaWdpbmFsLmNvbnRleHQgaGxpc3Qgb3JpZ2luYWwudmFsaWTin6kKCmVuZCBQUkEyNDMuSGVyYnJhbmQK', 'ClosedSourceIndicesAudit.lean': 'bW9kdWxlCnB1YmxpYyBpbXBvcnQgQ2hhbXBpb24uUFJBMjQzLlByb29mLkNsb3NlZFNvdXJjZUluZGljZXMKI2NoZWNrIEBQUkEyNDMuSGVyYnJhbmQuY2xvc2VkX2Zvcm11bGFfZml4ZWQKI3ByaW50IGF4aW9tcyBQUkEyNDMuSGVyYnJhbmQuY2xvc2VkX2Zvcm11bGFfZml4ZWQKI2NoZWNrIEBQUkEyNDMuSGVyYnJhbmQuRXhwYW5zaW9uLmdyb3VuZENsb3NlZF9ncm91bmQKI3ByaW50IGF4aW9tcyBQUkEyNDMuSGVyYnJhbmQuRXhwYW5zaW9uLmdyb3VuZENsb3NlZF9ncm91bmQKI2NoZWNrIEBQUkEyNDMuSGVyYnJhbmQuQ29udGV4dEV4cGFuc2lvbi5ncm91bmRDbG9zZWRfZ3JvdW5kCiNwcmludCBheGlvbXMgUFJBMjQzLkhlcmJyYW5kLkNvbnRleHRFeHBhbnNpb24uZ3JvdW5kQ2xvc2VkX2dyb3VuZAojY2hlY2sgQFBSQTI0My5IZXJicmFuZC5Db250ZXh0RXhwYW5zaW9uLmdyb3VuZENsb3NlZF92YWxpZAojcHJpbnQgYXhpb21zIFBSQTI0My5IZXJicmFuZC5Db250ZXh0RXhwYW5zaW9uLmdyb3VuZENsb3NlZF92YWxpZAojY2hlY2sgQFBSQTI0My5IZXJicmFuZC5ncm91bmRFeHRyYWN0ZWRPcmlnaW5hbAojcHJpbnQgYXhpb21zIFBSQTI0My5IZXJicmFuZC5ncm91bmRFeHRyYWN0ZWRPcmlnaW5hbAo=', 'Q218/Coverage64/Assembly.lean': 'bW9kdWxlCnB1YmxpYyBpbXBvcnQgUTIxOC5DaGVja0NvdmVyYWdlNjQKCi8tIQpKb2luIGFscmVhZHkgcHJvdmVkIGNvbnRpZ3VvdXMgY292ZXJhZ2UgaW50ZXJ2YWxzIGZvciB0aGUgZXhhY3QgUTIxOCBwcm9ncmFtLgpUaGUgaHlwb3RoZXNlcyBhcmUgdGhlIGFjdHVhbCBjaHVuayBleHBvcnRzLCBpbmNsdWRpbmcgc291cmNlIHJlc29sdXRpb24gYW5kCmFsbC1pbnB1dCBpbXBsZW1lbnRhdGlvbi4gVGhlc2UgbGVtbWFzIHBlcmZvcm0gbm8gbmV3IGluc3RydWN0aW9uIGNoZWNrcyBhbmQKZG8gbm90IGFzc2VydCB0aGF0IGFueSB1bmNoZWNrZWQgaW50ZXJ2YWwgaXMgY292ZXJlZC4KLS8KCnB1YmxpYyBzZWN0aW9uCm5hbWVzcGFjZSBRMjE4LkNvdmVyYWdlNjQKb3BlbiBNNi5Tb3VyY2UgUTIxOC5DaGVja0NvdmVyYWdlNjQKCi8tLSBKb2luIHR3byBpbnRlcnZhbHMgc2hhcmluZyB0aGVpciBleGNsdWRlZC9pbmNsdWRlZCBib3VuZGFyeS4gLS8KdGhlb3JlbSBjb3ZlcmFnZV9qb2luIHtsbyBtaWQgaGkgOiBOYXR9CiAgICAobGVmdCA6IOKIgCAoaSA6IEluZGV4KSwgbG8g4omkIGkudmFsIOKGkiBpLnZhbCA8IG1pZCDihpIKICAgICAg4oiDIGNvZGUsIHJlc29sdmVBdCBRMjE4LlByb2dyYW0uc2l0ZXMgaS52YWwgPSBzb21lIGNvZGUg4oinIEltcGxlbWVudHMgaSBjb2RlKQogICAgKHJpZ2h0IDog4oiAIChpIDogSW5kZXgpLCBtaWQg4omkIGkudmFsIOKGkiBpLnZhbCA8IGhpIOKGkgogICAgICDiiIMgY29kZSwgcmVzb2x2ZUF0IFEyMTguUHJvZ3JhbS5zaXRlcyBpLnZhbCA9IHNvbWUgY29kZSDiiKcgSW1wbGVtZW50cyBpIGNvZGUpIDoKICAgIOKIgCAoaSA6IEluZGV4KSwgbG8g4omkIGkudmFsIOKGkiBpLnZhbCA8IGhpIOKGkgogICAgICDiiIMgY29kZSwgcmVzb2x2ZUF0IFEyMTguUHJvZ3JhbS5zaXRlcyBpLnZhbCA9IHNvbWUgY29kZSDiiKcgSW1wbGVtZW50cyBpIGNvZGUgOj0gYnkKICBpbnRybyBpIGhsbyBoaGkKICBieV9jYXNlcyBobWlkIDogaS52YWwgPCBtaWQKICDCtyBleGFjdCBsZWZ0IGkgaGxvIGhtaWQKICDCtyBleGFjdCByaWdodCBpIChOYXQubGVfb2Zfbm90X2x0IGhtaWQpIGhoaQoKLy0tIEEgam9pbmVkIHByb29mIGZvciB0aGUgZXhhY3QgdmFsaWQtaW5kZXggaW50ZXJ2YWwgeWllbGRzIGZ1bGwgY292ZXJhZ2UuIC0vCnRoZW9yZW0gY292ZXJhZ2Vfb2ZfZnVsbF9yYW5nZQogICAgKGNvdmVyZWQgOiDiiIAgKGkgOiBJbmRleCksIDAg4omkIGkudmFsIOKGkiBpLnZhbCA8IDQ3MDIg4oaSCiAgICAgIOKIgyBjb2RlLCByZXNvbHZlQXQgUTIxOC5Qcm9ncmFtLnNpdGVzIGkudmFsID0gc29tZSBjb2RlIOKIpyBJbXBsZW1lbnRzIGkgY29kZSkgOgogICAgQ292ZXJhZ2UgOj0gYnkKICBpbnRybyBpCiAgZXhhY3QgY292ZXJlZCBpIChOYXQuemVyb19sZSBpLnZhbCkgaS5pc0x0CgplbmQgUTIxOC5Db3ZlcmFnZTY0Cg==', 'Q218/Coverage64/AssemblyAudit.lean': 'bW9kdWxlCnB1YmxpYyBpbXBvcnQgUTIxOC5Db3ZlcmFnZTY0LkFzc2VtYmx5CgojcHJpbnQgYXhpb21zIFEyMTguQ292ZXJhZ2U2NC5jb3ZlcmFnZV9qb2luCiNwcmludCBheGlvbXMgUTIxOC5Db3ZlcmFnZTY0LmNvdmVyYWdlX29mX2Z1bGxfcmFuZ2UKI2NoZWNrIFEyMTguQ292ZXJhZ2U2NC5jb3ZlcmFnZV9qb2luCiNjaGVjayBRMjE4LkNvdmVyYWdlNjQuY292ZXJhZ2Vfb2ZfZnVsbF9yYW5nZQo='}
HASHES={'Champion/PRA243/Proof/ClosedSourceIndices.lean': '97e0cae0c75beed7de50ea64291a1917fd5a3286ca1779053d9c8c11a72e393e', 'ClosedSourceIndicesAudit.lean': '501241dbfc1e489469a33697fc916e15eb1da7e7dbcbb3effbc94ff59ec4de07', 'Q218/Coverage64/Assembly.lean': '1c404b1cb5b82cb5bb60182dce37ef50752c637aaca9378569bff9e862fea982', 'Q218/Coverage64/AssemblyAudit.lean': '6fbe4bbac296916be2ce589ad705cafc0f5c01813f41ca12456dd202bb41e5d4'}

import base64
OUT=Path('C:/K215Proof/Champions20261113/next-lemmas36');OUT.mkdir(parents=True,exist_ok=True)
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

qout=Path('C:/K215Proof/Champions20261113/next-lemmas34')
qj=qout/'q218-queue0046_0430-results.jsonl'
qrows=[json.loads(x) for x in qj.read_text().splitlines() if x] if qj.exists() else []
qstate={'utc':time.strftime('%Y-%m-%dT%H:%M:%SZ',time.gmtime()),'leaf_results':json.loads((qout/'results.json').read_text()) if (qout/'results.json').exists() else [],'completed_chunks':sum(bool(r['pass']) for r in qrows),'last_chunk':qrows[-1] if qrows else None,'complete_file_exists':(qout/'q218-queue0046_0430-complete.json').exists()}

import zlib
bundle=json.dumps({'results':results,'queue34_snapshot':qstate}).encode()
print('RESULTS_B64='+base64.b64encode(zlib.compress(bundle,9)).decode(),flush=True)
print('RAW_SHA256='+hashlib.sha256(bundle).hexdigest(),flush=True)
assert all(x['pass'] for x in results),'One or more Lean checks failed; inspect results.json'
