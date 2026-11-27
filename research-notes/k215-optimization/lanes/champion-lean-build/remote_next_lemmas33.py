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

DATA={'Champion/K214/Semantic/NumericEmitter.lean': 'bW9kdWxlCnB1YmxpYyBpbXBvcnQgQ2hhbXBpb24uSzIxNC5TZW1hbnRpYy5OdW1lcmljU2VlZAoKLy0hClRoZSBleGFjdCBLMjE0IEFYIGhlYWQgc3RhY2sgYW5kIHRoZSBhcml0aG1ldGljIHNhZmV0eSBmYWN0cyBuZWVkZWQgYnkgaXRzClNoaWZ0IHNlbGVjdG9ycy4gVGhlIGFjY2VwdGVkIHNvdXJjZSBzd2FwcyBhbGwgRC9IIG9jY3VycmVuY2VzIGluIGhlYWQgNS4KVGhlIG90aGVyIGhlYWRzIHJldGFpbiB0aGVpciBhY3R1YWwgcmVnaXN0ZXIgb3JkZXI7IGluIHBhcnRpY3VsYXIgbG9naWNhbApoZWFkcyAzIGFuZCA0IHJlY2VpdmUgSCxELEEsIG5vdCB0aGUgY29tbWFuZCBBUEkncyBkaXNwbGF5ZWQgRCxBLEggb3JkZXIuClRoaXMgcHJvdmVzIHRoZSB0YWcvc2l6ZSBwcmVtaXNlcywgbm90IHRoZSBwcmltaXRpdmUgc291cmNlIHNpbXVsYXRpb24uCi0vCgpAW2V4cG9zZV0gcHVibGljIHNlY3Rpb24KbmFtZXNwYWNlIEsyMTQuTnVtZXJpYwoKb3BlbiBQQTE5Ni5Mb2dpYyAod2ltIHdhbCB3ZXEgd24gd2V4IGhlYWQxIGhlYWQyIGhlYWQzIGhlYWQ0IGhlYWQ2IHJobzgpCgovLS0gQWNjZXB0ZWQgSDU6IHRoZSBxdWFudGlmaWVkIHZhcmlhYmxlIGlzIEggYW5kIHRoZSBlcXVhbGl0eSBpcyBIPUQuIC0vCmRlZiBuYXRpdmVIZWFkNSAoRCBIIDogTmF0KSA6IE5hdCA6PSB3ZXggSCAod2VxIEggRCkKCi8tLSBUb3AtdG8tYm90dG9tIEFYIHN0YWNrOyB0aGUgc2F2ZWQgaW5jb21pbmcgdG9wIGlzIGFwcGVuZGVkIHNlcGFyYXRlbHkuIC0vCmRlZiBuYXRpdmVIZWFkcyAoRCBIIEEgZCBoIDogTmF0KSA6IExpc3QgTmF0IDo9CiAgW2hlYWQ2IEQgQSBILCBuYXRpdmVIZWFkNSBEIEgsIGhlYWQ0IEggRCBBLCBoZWFkMyBIIEQgQSwKICAgaGVhZDIgRCBBIEgsIGhlYWQxIEQgSCwgcmhvOCBEIEEgSCBkLCB3YWwgZCBoXQoKLy0tIFRoZSBhY3R1YWwgY29sbGlzaW9uIGJyYW5jaCByZXR1cm5zIHplcm87IGl0IGRvZXMgbm90IGVtaXQgYW4gaW52YWxpZCBnYXRlLiAtLwpkZWYgZ2F0ZVZhbHVlIChhIGIgYyA6IE5hdCkgOiBOYXQgOj0KICBpZiBjID0gYSDiiKggYyA9IGIgdGhlbiAwIGVsc2UgZ2F0ZUNvZGUgYSBiIGMKCnRoZW9yZW0gbmF0aXZlSGVhZHNfbGVuZ3RoIChEIEggQSBkIGggOiBOYXQpIDoKICAgIChuYXRpdmVIZWFkcyBEIEggQSBkIGgpLmxlbmd0aCA9IDggOj0gcmZsCgovLS0gUG9zaXRpb24gc2V2ZW4gaXMgdGhlIHVuY2hhbmdlZCBnZW5lcmFsaXphdGlvbiByb3cuIC0vCnRoZW9yZW0gbmF0aXZlSGVhZHNfZ2VuZXJhbGl6YXRpb24gKEQgSCBBIGQgaCA6IE5hdCkgOgogICAgKG5hdGl2ZUhlYWRzIEQgSCBBIGQgaClbN10gPSB3YWwgZCBoIDo9IHJmbAoKdGhlb3JlbSBpbXBsaWNhdGlvbl9ldmVuIChhIGIgOiBOYXQpIDogd2ltIGEgYiAlIDIgPSAwIDo9IGJ5CiAgc2ltcCBbd2ltLCBOYXQubXVsX21vZF0KCnRoZW9yZW0gdW5pdmVyc2FsX2V2ZW4gKGEgYiA6IE5hdCkgOiB3YWwgYSBiICUgMiA9IDAgOj0gYnkKICBzaW1wIFt3YWwsIE5hdC5hZGRfbW9kLCBOYXQubXVsX21vZF0KCnRoZW9yZW0gdW5pdmVyc2FsX2dlX3R3byAoYSBiIDogTmF0KSA6IDIg4omkIHdhbCBhIGIgOj0gYnkKICB1bmZvbGQgd2FsCiAgb21lZ2EKCi8tLSBBbGwgZWlnaHQgYWN0dWFsIGhlYWRzIGFyZSBldmVuLCBmb3IgdW5yZXN0cmljdGVkIGluY29taW5nIHJlZ2lzdGVyIHZhbHVlcy4gLS8KdGhlb3JlbSBuYXRpdmVIZWFkc19ldmVuIChEIEggQSBkIGggbiA6IE5hdCkKICAgIChobiA6IG4g4oiIIG5hdGl2ZUhlYWRzIEQgSCBBIGQgaCkgOiBuICUgMiA9IDAgOj0gYnkKICBzaW1wIG9ubHkgW25hdGl2ZUhlYWRzLCBMaXN0Lm1lbV9jb25zLCBMaXN0Lm1lbV9zaW5nbGV0b25dIGF0IGhuCiAgcmNhc2VzIGhuIHdpdGggcmZsIHwgcmZsIHwgcmZsIHwgcmZsIHwgcmZsIHwgcmZsIHwgcmZsIHwgcmZsCiAgYWxsX2dvYWxzCiAgICBzaW1wIG9ubHkgW2hlYWQxLCBoZWFkMiwgaGVhZDMsIGhlYWQ0LCBuYXRpdmVIZWFkNSwgaGVhZDYsIHJobzgsCiAgICAgIHdleCwgd24sIGltcGxpY2F0aW9uX2V2ZW4sIHVuaXZlcnNhbF9ldmVuXQoKLy0tIFRoZSBnYXRlIGlzIGV2ZW4gaW4gYm90aCB0aGUgdmFsaWQgYW5kIHRoZSBjb2xsaXNpb24gY2FzZXMuIC0vCnRoZW9yZW0gZ2F0ZVZhbHVlX2V2ZW4gKGEgYiBjIDogTmF0KSA6IGdhdGVWYWx1ZSBhIGIgYyAlIDIgPSAwIDo9IGJ5CiAgdW5mb2xkIGdhdGVWYWx1ZQogIHNwbGl0CiAgwrcgcmZsCiAgwrcgc2ltcCBvbmx5IFtnYXRlQ29kZSwgd24sIGltcGxpY2F0aW9uX2V2ZW5dCgp0aGVvcmVtIGV2ZW5fc3VtX25lX29uZSAoYSBiIDogTmF0KSAoaGEgOiBhICUgMiA9IDApIChoYiA6IGIgJSAyID0gMCkgOgogICAgYSArIGIg4omgIDEgOj0gYnkKICBvbWVnYQoKLy0tIFRoZSBpbW1lZGlhdGUgU2hpZnQgYWZ0ZXIgQVggY2Fubm90IGhhbHQ6IEFYIHJlc2V0cyBIIHRvIHplcm8uIC0vCnRoZW9yZW0gZ2F0ZVZhbHVlX3NoaWZ0X3NhZmUgKGEgYiBjIDogTmF0KSA6IGdhdGVWYWx1ZSBhIGIgYyArIDAg4omgIDEgOj0KICBldmVuX3N1bV9uZV9vbmUgXyBfIChnYXRlVmFsdWVfZXZlbiBhIGIgYykgKGJ5IGRlY2lkZSkKCi8tLSBFYWNoIGhlYWQtdG8taGVhZCBTaGlmdCBpcyBzYWZlLCBpbmNsdWRpbmcgdHJhbnNpdGlvbnMgZnJvbSBhIHplcm8gcmVnaXN0ZXIuIC0vCnRoZW9yZW0gbmF0aXZlSGVhZF9zaGlmdF9zYWZlIChEIEggQSBkIGggbiBwcmV2aW91cyA6IE5hdCkKICAgIChobiA6IG4g4oiIIG5hdGl2ZUhlYWRzIEQgSCBBIGQgaCkgKGhwIDogcHJldmlvdXMgJSAyID0gMCkgOgogICAgcHJldmlvdXMgKyBuIOKJoCAxIDo9CiAgZXZlbl9zdW1fbmVfb25lIF8gXyBocCAobmF0aXZlSGVhZHNfZXZlbiBEIEggQSBkIGggbiBobikKCi8tLSBUaGUgZmluYWwgZ2VuZXJhbGl6YXRpb24gcm93IGNhbm5vdCBoYWx0IGFnYWluc3QgYW55IHNhdmVkIGluY29taW5nIHRvcC4gLS8KdGhlb3JlbSBnZW5lcmFsaXphdGlvbl9zYXZlZF9zaGlmdF9zYWZlIChkIGggc2F2ZWQgOiBOYXQpIDogd2FsIGQgaCArIHNhdmVkIOKJoCAxIDo9IGJ5CiAgaGF2ZSBoZ2UgOj0gdW5pdmVyc2FsX2dlX3R3byBkIGgKICBvbWVnYQoKZW5kIEsyMTQuTnVtZXJpYwo=', 'Champion/PRA243/Proof/ClosedGrounding.lean': 'bW9kdWxlCgpwdWJsaWMgaW1wb3J0IENoYW1waW9uLlBSQTI0My5Qcm9vZi5FeHBhbnNpb25TdWJzdGl0dXRpb24KcHVibGljIGltcG9ydCBDaGFtcGlvbi5QUkEyNDMuUHJvb2YuQ3V0RnJlZUV4dHJhY3Rpb24KCi8tIQpHcm91bmQgdGhlIGFjdHVhbCBmaW5pdGUgZXhwYW5zaW9uIGJ5IHJlcGxhY2luZyBldmVyeSBmcmVlIHZhcmlhYmxlIHdpdGggYQpzdXBwbGllZCBjbG9zZWQgdGVybS4gVGhlIHJlc3VsdCByZXRhaW5zIGFsbCBvY2N1cnJlbmNlcyBhbmQgd2l0bmVzcyBicmFuY2hlczsKZXZlcnkgcmVjb3JkZWQgd2l0bmVzcyBhbmQgZXZlcnkgYXJndW1lbnQgaW4gaXRzIGZpbml0ZSByZWFkaW5nIGlzIGNsb3NlZC4KLS8KCkBbZXhwb3NlXSBwdWJsaWMgc2VjdGlvbgoKbmFtZXNwYWNlIFBSQTI0My5IZXJicmFuZAoKb3BlbiBGRkwuRmlyc3RPcmRlcgoKdmFyaWFibGUge0wgOiBMYW5ndWFnZX0KCi8tLSBSZXBsYWNlIGVhY2ggbmFtZWQgZnJlZSB2YXJpYWJsZSBieSB0aGUgc2FtZSByZXByZXNlbnRlZCBjbG9zZWQgdGVybS4gLS8KZGVmIGNsb3NlZFN1YnN0aXR1dGlvbiAoemVybyA6IENsb3NlZFRlcm0gTCkgOiBOYXQg4oaSIFN5bnRhY3RpY1Rlcm0gTCA6PQogIGZ1biBfID0+IFJldy5lbWIgemVybwoKLy0tIFRoZSByZXBsYWNlbWVudCByZW1vdmVzIGV2ZXJ5IGZyZWUgdmFyaWFibGUgZnJvbSBhbiBhcmJpdHJhcnkgaW5wdXQgdGVybS4gLS8KdGhlb3JlbSBjbG9zZWRTdWJzdGl0dXRpb25fdGVybSAoemVybyA6IENsb3NlZFRlcm0gTCkgKHQgOiBTeW50YWN0aWNUZXJtIEwpIDoKICAgIChSZXcucmV3cml0ZSAoY2xvc2VkU3Vic3RpdHV0aW9uIHplcm8pIHQpLmZyZWVWYXJpYWJsZXMgPSDiiIUgOj0gYnkKICBhcHBseSBGaW5zZXQuZXFfZW1wdHlfb2ZfZm9yYWxsX25vdE1lbQogIGludHJvIHggaHgKICByY2FzZXMgU2VtaXRlcm0uZnZhcj9fcmV3IGh4IHdpdGggaGIgfCBoZgogIMK3IHJjYXNlcyBoYiB3aXRoIOKfqGksIGhp4p+pCiAgICBleGFjdCBGaW4uZWxpbTAgaQogIMK3IHJjYXNlcyBoZiB3aXRoIOKfqHosIGh6LCBoZnJlZeKfqQogICAgY2hhbmdlIHgg4oiIIChSZXcucmV3cml0ZSAoY2xvc2VkU3Vic3RpdHV0aW9uIHplcm8pIChTZW1pdGVybS5mdmFyIHopKS5mcmVlVmFyaWFibGVzIGF0IGhmcmVlCiAgICBydyBbUmV3LnJld3JpdGVfZnZhcl0gYXQgaGZyZWUKICAgIGNoYW5nZSB4IOKIiCAoUmV3LmVtYiB6ZXJvIDogU3ludGFjdGljVGVybSBMKS5mcmVlVmFyaWFibGVzIGF0IGhmcmVlCiAgICBydyBbU2VtaXRlcm0uZnJlZVZhcmlhYmxlc19lbWJdIGF0IGhmcmVlCiAgICBzaW1wYSB1c2luZyBoZnJlZQoKbmFtZXNwYWNlIEV4cGFuc2lvbgoKLy0tIEFsbCByZWNvcmRlZCB3aXRuZXNzZXMgYW5kIGFsbCBhdG9tIGFyZ3VtZW50cyBpbiB0aGUgZmluaXRlIHJlYWRpbmcgYXJlIGNsb3NlZC4gLS8KZGVmIEdyb3VuZCB7QSA6IFByb3Bvc2l0aW9uIEx9IChlIDogRXhwYW5zaW9uIEwgQSkgOiBQcm9wIDo9CiAgbWF0Y2ggZSB3aXRoCiAgfCAudmVydW0gPT4gVHJ1ZQogIHwgLmZhbHN1bSA9PiBUcnVlCiAgfCAucmVsIF8gdHMgPT4g4oiAIGksICh0cyBpKS5mcmVlVmFyaWFibGVzID0g4oiFCiAgfCAubnJlbCBfIHRzID0+IOKIgCBpLCAodHMgaSkuZnJlZVZhcmlhYmxlcyA9IOKIhQogIHwgLmFuZCBsZWZ0IHJpZ2h0ID0+IEdyb3VuZCBsZWZ0IOKIpyBHcm91bmQgcmlnaHQKICB8IC5vciBsZWZ0IHJpZ2h0ID0+IEdyb3VuZCBsZWZ0IOKIpyBHcm91bmQgcmlnaHQKICB8IC5leHNOaWwgXyA9PiBUcnVlCiAgfCAuZXhzQ29ucyB0IGhlYWQgdGFpbCA9PiB0LmZyZWVWYXJpYWJsZXMgPSDiiIUg4oinIEdyb3VuZCBoZWFkIOKIpyBHcm91bmQgdGFpbAoKLy0tIFRyYW5zcG9ydCBvZiBhIGZvcm11bGEgaW5kZXggY2hhbmdlcyBubyB3aXRuZXNzIG9yIGF0b20gdGVybS4gLS8KdGhlb3JlbSBncm91bmRfY2FzdCB7QSBCIDogUHJvcG9zaXRpb24gTH0gKGggOiBBID0gQikgKGUgOiBFeHBhbnNpb24gTCBBKSA6CiAgICBHcm91bmQgKGNhc3QgaCBlKSDihpQgR3JvdW5kIGUgOj0gYnkKICBjYXNlcyBoCiAgcmZsCgovLS0gQ2xvc2VkIHN1YnN0aXR1dGlvbiBncm91bmRzIGV2ZXJ5IHdpdG5lc3MgYW5kIGF0b20gaW4gdGhlIGFjdHVhbCB0eXBlZCBleHBhbnNpb24uIC0vCnRoZW9yZW0gc3Vic3RDbG9zZWRfZ3JvdW5kICh6ZXJvIDogQ2xvc2VkVGVybSBMKSB7QSA6IFByb3Bvc2l0aW9uIEx9IChlIDogRXhwYW5zaW9uIEwgQSkgOgogICAgR3JvdW5kIChzdWJzdEZyZWUgKGNsb3NlZFN1YnN0aXR1dGlvbiB6ZXJvKSBlKSA6PSBieQogIGluZHVjdGlvbiBlIHdpdGgKICB8IHZlcnVtID0+IGV4YWN0IFRydWUuaW50cm8KICB8IGZhbHN1bSA9PiBleGFjdCBUcnVlLmludHJvCiAgfCByZWwgciB0cyA9PgogICAgICBpbnRybyBpCiAgICAgIGV4YWN0IGNsb3NlZFN1YnN0aXR1dGlvbl90ZXJtIHplcm8gKHRzIGkpCiAgfCBucmVsIHIgdHMgPT4KICAgICAgaW50cm8gaQogICAgICBleGFjdCBjbG9zZWRTdWJzdGl0dXRpb25fdGVybSB6ZXJvICh0cyBpKQogIHwgYW5kIGxlZnQgcmlnaHQgaWhMZWZ0IGloUmlnaHQgPT4gZXhhY3Qg4p+oaWhMZWZ0LCBpaFJpZ2h04p+pCiAgfCBvciBsZWZ0IHJpZ2h0IGloTGVmdCBpaFJpZ2h0ID0+IGV4YWN0IOKfqGloTGVmdCwgaWhSaWdodOKfqQogIHwgZXhzTmlsIGhBID0+IGV4YWN0IFRydWUuaW50cm8KICB8IGV4c0NvbnMgdCBoZWFkIHRhaWwgaWhIZWFkIGloVGFpbCA9PgogICAgICBleGFjdCDin6hjbG9zZWRTdWJzdGl0dXRpb25fdGVybSB6ZXJvIHQsIChncm91bmRfY2FzdCBfIF8pLm1wciBpaEhlYWQsIGloVGFpbOKfqQoKZW5kIEV4cGFuc2lvbgoKbmFtZXNwYWNlIENvbnRleHRFeHBhbnNpb24KCi8tLSBFdmVyeSBvY2N1cnJlbmNlIGluIHRoZSBmaW5pdGUgZXhwYW5zaW9uIGNvbnRleHQgaXMgZ3JvdW5kLiAtLwpkZWYgR3JvdW5kIHt4cyA6IExpc3QgKFByb3Bvc2l0aW9uIEwpfSAoZSA6IENvbnRleHRFeHBhbnNpb24gTCB4cykgOiBQcm9wIDo9CiAgbWF0Y2ggZSB3aXRoCiAgfCAubmlsID0+IFRydWUKICB8IC5jb25zIGhlYWQgdGFpbCA9PiBFeHBhbnNpb24uR3JvdW5kIGhlYWQg4oinIEdyb3VuZCB0YWlsCgovLS0gVGhlIHdob2xlIG1hcHBlZCBjb250ZXh0IGlzIGdyb3VuZCwgd2l0aCBubyBvY2N1cnJlbmNlIGRpc2NhcmRlZC4gLS8KdGhlb3JlbSBzdWJzdENsb3NlZF9ncm91bmQgKHplcm8gOiBDbG9zZWRUZXJtIEwpIHt4cyA6IExpc3QgKFByb3Bvc2l0aW9uIEwpfQogICAgKGUgOiBDb250ZXh0RXhwYW5zaW9uIEwgeHMpIDogR3JvdW5kIChzdWJzdEZyZWUgKGNsb3NlZFN1YnN0aXR1dGlvbiB6ZXJvKSBlKSA6PSBieQogIGluZHVjdGlvbiBlIHdpdGgKICB8IG5pbCA9PiBleGFjdCBUcnVlLmludHJvCiAgfCBjb25zIGhlYWQgdGFpbCBpaCA9PiBleGFjdCDin6hFeHBhbnNpb24uc3Vic3RDbG9zZWRfZ3JvdW5kIHplcm8gaGVhZCwgaWjin6kKCmVuZCBDb250ZXh0RXhwYW5zaW9uCgovLS0KVGhlIGNvbnRleHQgYWN0dWFsbHkgZXh0cmFjdGVkIGZyb20gdGhlIGN1dC1mcmVlIHByb29mIGJlY29tZXMgYm90aCBncm91bmQKYW5kIHByb3Bvc2l0aW9uYWxseSB2YWxpZCBhZnRlciByZXBsYWNpbmcgYWxsIG5hbWVkIHZhcmlhYmxlcyBieSBhIGNsb3NlZCB0ZXJtLgotLwp0aGVvcmVtIGV4dHJhY3RlZF9jbG9zZWRfZ3JvdW5kX3ZhbGlkIFtMLkRlY2lkYWJsZUVxXSAoemVybyA6IENsb3NlZFRlcm0gTCkKICAgIHtHYW1tYSA6IExLLlNlcXVlbnQgTH0gKGQgOiBMSy5EZXJpdmF0aW9uIEdhbW1hKQogICAgKGhjdXQgOiBkLklzQ3V0RnJlZSkgKGhmcmFnIDogU2VxdWVudEZyYWdtZW50IEdhbW1hKSA6CiAgICBDb250ZXh0RXhwYW5zaW9uLkdyb3VuZAogICAgICAoQ29udGV4dEV4cGFuc2lvbi5zdWJzdEZyZWUgKGNsb3NlZFN1YnN0aXR1dGlvbiB6ZXJvKSAoZXh0cmFjdCBkIGhjdXQgaGZyYWcpLmNvbnRleHQpIOKIpwogICAgKENvbnRleHRFeHBhbnNpb24uc3Vic3RGcmVlIChjbG9zZWRTdWJzdGl0dXRpb24gemVybykgKGV4dHJhY3QgZCBoY3V0IGhmcmFnKS5jb250ZXh0KS52YWxpZCA6PQogIOKfqENvbnRleHRFeHBhbnNpb24uc3Vic3RDbG9zZWRfZ3JvdW5kIHplcm8gKGV4dHJhY3QgZCBoY3V0IGhmcmFnKS5jb250ZXh0LAogICAgQ29udGV4dEV4cGFuc2lvbi5zdWJzdEZyZWVfdmFsaWQgKGNsb3NlZFN1YnN0aXR1dGlvbiB6ZXJvKQogICAgICAoZXh0cmFjdCBkIGhjdXQgaGZyYWcpLmNvbnRleHQgKGV4dHJhY3QgZCBoY3V0IGhmcmFnKS52YWxpZOKfqQoKZW5kIFBSQTI0My5IZXJicmFuZAo=', 'NumericEmitterAudit.lean': 'bW9kdWxlCnB1YmxpYyBpbXBvcnQgQ2hhbXBpb24uSzIxNC5TZW1hbnRpYy5OdW1lcmljRW1pdHRlcgojY2hlY2sgQEsyMTQuTnVtZXJpYy5uYXRpdmVIZWFkc19ldmVuCiNwcmludCBheGlvbXMgSzIxNC5OdW1lcmljLm5hdGl2ZUhlYWRzX2V2ZW4KI2NoZWNrIEBLMjE0Lk51bWVyaWMuZ2F0ZVZhbHVlX2V2ZW4KI3ByaW50IGF4aW9tcyBLMjE0Lk51bWVyaWMuZ2F0ZVZhbHVlX2V2ZW4KI2NoZWNrIEBLMjE0Lk51bWVyaWMuZ2F0ZVZhbHVlX3NoaWZ0X3NhZmUKI3ByaW50IGF4aW9tcyBLMjE0Lk51bWVyaWMuZ2F0ZVZhbHVlX3NoaWZ0X3NhZmUKI2NoZWNrIEBLMjE0Lk51bWVyaWMubmF0aXZlSGVhZF9zaGlmdF9zYWZlCiNwcmludCBheGlvbXMgSzIxNC5OdW1lcmljLm5hdGl2ZUhlYWRfc2hpZnRfc2FmZQojY2hlY2sgQEsyMTQuTnVtZXJpYy5nZW5lcmFsaXphdGlvbl9zYXZlZF9zaGlmdF9zYWZlCiNwcmludCBheGlvbXMgSzIxNC5OdW1lcmljLmdlbmVyYWxpemF0aW9uX3NhdmVkX3NoaWZ0X3NhZmUK', 'ClosedGroundingAudit.lean': 'bW9kdWxlCnB1YmxpYyBpbXBvcnQgQ2hhbXBpb24uUFJBMjQzLlByb29mLkNsb3NlZEdyb3VuZGluZwojY2hlY2sgQFBSQTI0My5IZXJicmFuZC5jbG9zZWRTdWJzdGl0dXRpb25fdGVybQojcHJpbnQgYXhpb21zIFBSQTI0My5IZXJicmFuZC5jbG9zZWRTdWJzdGl0dXRpb25fdGVybQojY2hlY2sgQFBSQTI0My5IZXJicmFuZC5FeHBhbnNpb24uc3Vic3RDbG9zZWRfZ3JvdW5kCiNwcmludCBheGlvbXMgUFJBMjQzLkhlcmJyYW5kLkV4cGFuc2lvbi5zdWJzdENsb3NlZF9ncm91bmQKI2NoZWNrIEBQUkEyNDMuSGVyYnJhbmQuQ29udGV4dEV4cGFuc2lvbi5zdWJzdENsb3NlZF9ncm91bmQKI3ByaW50IGF4aW9tcyBQUkEyNDMuSGVyYnJhbmQuQ29udGV4dEV4cGFuc2lvbi5zdWJzdENsb3NlZF9ncm91bmQKI2NoZWNrIEBQUkEyNDMuSGVyYnJhbmQuZXh0cmFjdGVkX2Nsb3NlZF9ncm91bmRfdmFsaWQKI3ByaW50IGF4aW9tcyBQUkEyNDMuSGVyYnJhbmQuZXh0cmFjdGVkX2Nsb3NlZF9ncm91bmRfdmFsaWQK'}
HASHES={'Champion/K214/Semantic/NumericEmitter.lean': 'f49cb048e8a17a847e5a29584ffefa13f238107e7c013beccaede3da0f0c854a', 'Champion/PRA243/Proof/ClosedGrounding.lean': '504d2ef43f88292c89fdb35b2bab0553e33d299760e626e2a0a51973151ec0b3', 'NumericEmitterAudit.lean': 'f0343cbe0b86d0c7298c563ff99b5a62262bb15be97222424fea7af01fc03689', 'ClosedGroundingAudit.lean': '5a8f726926d013d14cca54d0b2a4f969bcc30797cc313850069c0b516451968a'}

import base64
OUT=Path('C:/K215Proof/Champions20261113/next-lemmas33');OUT.mkdir(parents=True,exist_ok=True)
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
bundle=json.dumps({'results':results}).encode()
print('RESULTS_B64='+base64.b64encode(zlib.compress(bundle,9)).decode(),flush=True)
print('RAW_SHA256='+hashlib.sha256(bundle).hexdigest(),flush=True)
assert all(x['pass'] for x in results),'One or more Lean checks failed; inspect results.json'
