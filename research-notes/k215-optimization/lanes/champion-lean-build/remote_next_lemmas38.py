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

DATA={'Champion/EFA303/Proof/NamedSubstitution.lean': 'bW9kdWxlDQpwdWJsaWMgaW1wb3J0IENoYW1waW9uLkVGQTMwMy5NZWFuaW5nDQoNCi8tIQ0KU3RydWN0dXJhbCBzdWJzdGl0dXRpb24gaWRlbnRpdGllcyBmb3IgdGhlIGV4YWN0IGZyb3plbiBuYW1lZCBFRkExIHN5bnRheC4NClNvdXJjZTogcmV2aWV3L2VmYTEtYWxwaGEtc3Vic3RpdHV0aW9uLXNvdXJjZS50eHQsIHNlY3Rpb24gMS4NClRoZSBwYXJ0aWFsIHN1YnN0aXR1dGlvbiBmdW5jdGlvbiBhbmQgYWxsIHNvdXJjZS1mYWNpbmcgZGVmaW5pdGlvbnMgcmVtYWluIHVuY2hhbmdlZC4NCi0vDQoNCnB1YmxpYyBzZWN0aW9uDQpuYW1lc3BhY2UgRUZBMS5TeW50YXgNCg0KLy0tIEEgbmFtZSBhYnNlbnQgZnJvbSB0aGUgbGl0ZXJhbCBzdXBwb3J0IGxpc3QgZmFpbHMgaXRzIEJvb2xlYW4gbWVtYmVyc2hpcCB0ZXN0LiAtLw0KdGhlb3JlbSBoYXNOYXRfZmFsc2Vfb2Zfbm90X21lbSAoeCA6IE5hdCkgKHhzIDogTGlzdCBOYXQpIChoIDogeCDiiIkgeHMpIDoNCiAgICBoYXNOYXQgeCB4cyA9IGZhbHNlIDo9IGJ5DQogIGluZHVjdGlvbiB4cyB3aXRoDQogIHwgbmlsID0+IHJmbA0KICB8IGNvbnMgeSB5cyBpaCA9Pg0KICAgICAgaGF2ZSBobmUgOiB4IOKJoCB5IDo9IExpc3QubmVfb2Zfbm90X21lbV9jb25zIGgNCiAgICAgIGhhdmUgaGIgOiAoeCA9PSB5KSA9IGZhbHNlIDo9DQogICAgICAgIEJvb2wuZXFfZmFsc2VfaWZmLm1wciAoZnVuIGh0ID0+IGhuZSAoZXFfb2ZfYmVxIGh0KSkNCiAgICAgIHJ3IFtoYXNOYXQsIGhiLCBpaCAoTGlzdC5ub3RfbWVtX29mX25vdF9tZW1fY29ucyBoKV0NCiAgICAgIHJmbA0KDQovLS0gUmVwbGFjaW5nIGEgdmFyaWFibGUgYnkgaXRzZWxmIGxlYXZlcyBldmVyeSB0ZXJtIHVuY2hhbmdlZC4gLS8NCnRoZW9yZW0gc3Vic3RUZXJtX3NlbGYgKHQgOiBUZXJtKSAoeCA6IE5hdCkgOg0KICAgIHN1YnN0VGVybSB0IHggKC52YXIgeCkgPSB0IDo9IGJ5DQogIGluZHVjdGlvbiB0IHdpdGgNCiAgfCB6ZXJvID0+IHJmbA0KICB8IHZhciBpID0+DQogICAgICBieV9jYXNlcyBoIDogaSA9IHgNCiAgICAgIMK3IHN1YnN0IGkNCiAgICAgICAgc2ltcCBvbmx5IFtzdWJzdFRlcm0sIGl0ZV90cnVlLCBpdGVfc2VsZl0NCiAgICAgIMK3IHNpbXAgb25seSBbc3Vic3RUZXJtLCBpZl9uZWcgaF0NCiAgfCBzdWNjIGEgaWggPT4gc2ltcCBvbmx5IFtzdWJzdFRlcm0sIGloXQ0KICB8IGFkZCBhIGIgaWhhIGloYiA9PiBzaW1wIG9ubHkgW3N1YnN0VGVybSwgaWhhLCBpaGJdDQogIHwgbXVsIGEgYiBpaGEgaWhiID0+IHNpbXAgb25seSBbc3Vic3RUZXJtLCBpaGEsIGloYl0NCiAgfCBwb3cgYSBiIGloYSBpaGIgPT4gc2ltcCBvbmx5IFtzdWJzdFRlcm0sIGloYSwgaWhiXQ0KDQpwcml2YXRlIHRoZW9yZW0gbm90X21lbV9sZWZ0IHt4IDogTmF0fSB7eHMgeXMgOiBMaXN0IE5hdH0NCiAgICAoaCA6IHgg4oiJIHhzICsrIHlzKSA6IHgg4oiJIHhzIDo9DQogIGZ1biBoeCA9PiBoIChMaXN0Lm1lbV9hcHBlbmQubXByIChPci5pbmwgaHgpKQ0KDQpwcml2YXRlIHRoZW9yZW0gbm90X21lbV9yaWdodCB7eCA6IE5hdH0ge3hzIHlzIDogTGlzdCBOYXR9DQogICAgKGggOiB4IOKIiSB4cyArKyB5cykgOiB4IOKIiSB5cyA6PQ0KICBmdW4gaHggPT4gaCAoTGlzdC5tZW1fYXBwZW5kLm1wciAoT3IuaW5yIGh4KSkNCg0KLy0tIFN1YnN0aXR1dGlvbiBjYW5ub3QgY2hhbmdlIGEgdGVybSBpbiB3aGljaCBpdHMgcmVwbGFjZWQgbmFtZSBpcyBhYnNlbnQuIC0vDQp0aGVvcmVtIHN1YnN0VGVybV9lcV9vZl9ub3RfbWVtICh0IDogVGVybSkgKHggOiBOYXQpICh1IDogVGVybSkNCiAgICAoaCA6IHgg4oiJIHRlcm1WYXJzIHQpIDogc3Vic3RUZXJtIHQgeCB1ID0gdCA6PSBieQ0KICBpbmR1Y3Rpb24gdCB3aXRoDQogIHwgemVybyA9PiByZmwNCiAgfCB2YXIgaSA9Pg0KICAgICAgaGF2ZSBobmUgOiBpIOKJoCB4IDo9IGJ5DQogICAgICAgIGludHJvIGhpDQogICAgICAgIHN1YnN0IGkNCiAgICAgICAgZXhhY3QgaCAoTGlzdC5tZW1fc2luZ2xldG9uX3NlbGYgeCkNCiAgICAgIHNpbXAgb25seSBbc3Vic3RUZXJtLCBpZl9uZWcgaG5lXQ0KICB8IHN1Y2MgYSBpaCA9PiBleGFjdCBjb25nckFyZyBUZXJtLnN1Y2MgKGloIGgpDQogIHwgYWRkIGEgYiBpaGEgaWhiID0+DQogICAgICBzaW1wIG9ubHkgW3N1YnN0VGVybSwgaWhhIChub3RfbWVtX2xlZnQgaCksIGloYiAobm90X21lbV9yaWdodCBoKV0NCiAgfCBtdWwgYSBiIGloYSBpaGIgPT4NCiAgICAgIHNpbXAgb25seSBbc3Vic3RUZXJtLCBpaGEgKG5vdF9tZW1fbGVmdCBoKSwgaWhiIChub3RfbWVtX3JpZ2h0IGgpXQ0KICB8IHBvdyBhIGIgaWhhIGloYiA9Pg0KICAgICAgc2ltcCBvbmx5IFtzdWJzdFRlcm0sIGloYSAobm90X21lbV9sZWZ0IGgpLCBpaGIgKG5vdF9tZW1fcmlnaHQgaCldDQoNCi8tLSBSZXBsYWNpbmcgYSB2YXJpYWJsZSBieSBpdHNlbGYgYWx3YXlzIHN1Y2NlZWRzLCBpbmNsdWRpbmcgdW5kZXIgc2hhZG93aW5nLiAtLw0KdGhlb3JlbSBzdWJzdF9zZWxmIChhIDogRm9ybXVsYSkgKHggOiBOYXQpIDoNCiAgICBzdWJzdD8gYSB4ICgudmFyIHgpID0gc29tZSBhIDo9IGJ5DQogIGluZHVjdGlvbiBhIHdpdGgNCiAgfCBmYWxzdW0gPT4gcmZsDQogIHwgZXEgdCB1ID0+IHNpbXAgb25seSBbc3Vic3Q/LCBzdWJzdFRlcm1fc2VsZl0NCiAgfCBsdCB0IHUgPT4gc2ltcCBvbmx5IFtzdWJzdD8sIHN1YnN0VGVybV9zZWxmXQ0KICB8IGltcCBhIGIgaWhhIGloYiA9PiBzaW1wIG9ubHkgW3N1YnN0PywgaWhhLCBpaGIsIE9wdGlvbi5iaW5kX3NvbWVdDQogIHwgYWxsIGkgYSBpaCA9Pg0KICAgICAgYnlfY2FzZXMgaCA6IGkgPSB4DQogICAgICDCtyBzdWJzdCBpDQogICAgICAgIHNpbXAgb25seSBbc3Vic3Q/LCBiZXFfc2VsZl9lcV90cnVlLCBCb29sLnRydWVfb3IsIGlmX3RydWVdDQogICAgICDCtyBoYXZlIGhiIDogaGFzTmF0IGkgKHRlcm1WYXJzICgudmFyIHgpKSA9IGZhbHNlIDo9DQogICAgICAgICAgaGFzTmF0X2ZhbHNlX29mX25vdF9tZW0gaSBbeF0gKGJ5DQogICAgICAgICAgICBzaW1wYSBvbmx5IFtMaXN0Lm1lbV9zaW5nbGV0b25dIHVzaW5nIGgpDQogICAgICAgIHNpbXAgb25seSBbc3Vic3Q/LCBoYiwgQm9vbC5mYWxzZV9lcV90cnVlLCBpdGVfZmFsc2UsIGloLCBPcHRpb24uYmluZF9zb21lLCBpdGVfc2VsZl0NCg0KLy0tIEEgc3Vic3RpdHV0aW9uIGZvciBhIG5vbi1mcmVlIG5hbWUgc3VjY2VlZHMgd2l0aCB0aGUgZXhhY3Qgb3JpZ2luYWwgZm9ybXVsYS4gLS8NCnRoZW9yZW0gc3Vic3RfZXFfb2Zfbm90X2ZyZWUgKGEgOiBGb3JtdWxhKSAoeCA6IE5hdCkgKHUgOiBUZXJtKQ0KICAgIChoIDogeCDiiIkgZnJlZVZhcnMgYSkgOiBzdWJzdD8gYSB4IHUgPSBzb21lIGEgOj0gYnkNCiAgaW5kdWN0aW9uIGEgd2l0aA0KICB8IGZhbHN1bSA9PiByZmwNCiAgfCBlcSB0IHYgPT4NCiAgICAgIHNpbXAgb25seSBbc3Vic3Q/LCBzdWJzdFRlcm1fZXFfb2Zfbm90X21lbSB0IHggdSAobm90X21lbV9sZWZ0IGgpLA0KICAgICAgICBzdWJzdFRlcm1fZXFfb2Zfbm90X21lbSB2IHggdSAobm90X21lbV9yaWdodCBoKV0NCiAgfCBsdCB0IHYgPT4NCiAgICAgIHNpbXAgb25seSBbc3Vic3Q/LCBzdWJzdFRlcm1fZXFfb2Zfbm90X21lbSB0IHggdSAobm90X21lbV9sZWZ0IGgpLA0KICAgICAgICBzdWJzdFRlcm1fZXFfb2Zfbm90X21lbSB2IHggdSAobm90X21lbV9yaWdodCBoKV0NCiAgfCBpbXAgYSBiIGloYSBpaGIgPT4NCiAgICAgIHNpbXAgb25seSBbc3Vic3Q/LCBpaGEgKG5vdF9tZW1fbGVmdCBoKSwgaWhiIChub3RfbWVtX3JpZ2h0IGgpLCBPcHRpb24uYmluZF9zb21lXQ0KICB8IGFsbCBpIGEgXyA9Pg0KICAgICAgYnlfY2FzZXMgaGkgOiBpID0geA0KICAgICAgwrcgc3Vic3QgaQ0KICAgICAgICBzaW1wIG9ubHkgW3N1YnN0PywgYmVxX3NlbGZfZXFfdHJ1ZSwgQm9vbC50cnVlX29yLCBpZl90cnVlXQ0KICAgICAgwrcgaGF2ZSBoeCA6IHgg4oiJIGZyZWVWYXJzIGEgOj0gYnkNCiAgICAgICAgICBpbnRybyBoeA0KICAgICAgICAgIGFwcGx5IGgNCiAgICAgICAgICBleGFjdCBMaXN0Lm1lbV9maWx0ZXIubXByIOKfqGh4LCBieQ0KICAgICAgICAgICAgc2ltcGEgb25seSBbYm5lX2lmZl9uZV0gdXNpbmcgTmUuc3ltbSBoaeKfqQ0KICAgICAgICBoYXZlIGhiIDo9IGhhc05hdF9mYWxzZV9vZl9ub3RfbWVtIHggKGZyZWVWYXJzIGEpIGh4DQogICAgICAgIHNpbXAgb25seSBbc3Vic3Q/LCBoYiwgQm9vbC5ub3RfZmFsc2UsIEJvb2wub3JfdHJ1ZSwgaWZfdHJ1ZV0NCg0KZW5kIEVGQTEuU3ludGF4DQo=', 'NamedSubstitutionAudit.lean': 'bW9kdWxlDQpwdWJsaWMgaW1wb3J0IENoYW1waW9uLkVGQTMwMy5Qcm9vZi5OYW1lZFN1YnN0aXR1dGlvbg0KDQojcHJpbnQgYXhpb21zIEVGQTEuU3ludGF4Lmhhc05hdF9mYWxzZV9vZl9ub3RfbWVtDQojcHJpbnQgYXhpb21zIEVGQTEuU3ludGF4LnN1YnN0VGVybV9zZWxmDQojcHJpbnQgYXhpb21zIEVGQTEuU3ludGF4LnN1YnN0VGVybV9lcV9vZl9ub3RfbWVtDQojcHJpbnQgYXhpb21zIEVGQTEuU3ludGF4LnN1YnN0X3NlbGYNCiNwcmludCBheGlvbXMgRUZBMS5TeW50YXguc3Vic3RfZXFfb2Zfbm90X2ZyZWUNCg==', 'Champion/PRA243/Proof/ExistentialClosure.lean': 'bW9kdWxlCgpwdWJsaWMgaW1wb3J0IENoYW1waW9uLlBSQTI0My5Qcm9vZi5DbG9zZWRHcm91bmRpbmcKCi8tIQpUaGUgZXhhY3Qgb3V0ZXItcXVhbnRpZmllciB2aWV3IG9mIEZvdW5kYXRpb24ncyBpbm5lci1maXJzdCBleGlzdGVudGlhbAppdGVyYXRpb24gYW5kIGNsb3N1cmUuIEFsbCBib3VuZC1hcml0eSB0cmFuc3BvcnRzIGFyZSBleHBsaWNpdC4gVGhlIGZpbmFsCm9wZXJhdGlvbiB0cmFuc3BvcnRzIGFuIGFjdHVhbCBncm91bmRlZCBleHBhbnNpb24gdG8gaXRzIG91dGVyIGV4aXN0ZW50aWFsCmNvbnN0cnVjdG9yIHdpdGhvdXQgY2hhbmdpbmcgaXRzIHJlYWRpbmcgb3Igd2l0bmVzc2VzLgotLwoKQFtleHBvc2VdIHB1YmxpYyBzZWN0aW9uCgpuYW1lc3BhY2UgUFJBMjQzLkhlcmJyYW5kCgpvcGVuIEZGTC5GaXJzdE9yZGVyCgovLS0gVHJhbnNwb3J0IGluIGFuIGluZGV4ZWQgZmFtaWx5OyB0aGlzIGRvZXMgbm90IHJld3JpdGUgdmFyaWFibGUgdmFsdWVzLiAtLwpkZWYgaW5kZXhDYXN0IHthbHBoYSA6IE5hdCDihpIgVHlwZSp9IHtuIG0gOiBOYXR9IChoIDogbiA9IG0pIChhIDogYWxwaGEgbikgOgogICAgYWxwaGEgbSA6PSBoIOKWuCBhCgp0aGVvcmVtIGluZGV4Q2FzdF90cmFucyB7YWxwaGEgOiBOYXQg4oaSIFR5cGUqfSB7biBtIGsgOiBOYXR9CiAgICAoaCA6IG4gPSBtKSAoZyA6IG0gPSBrKSAoYSA6IGFscGhhIG4pIDoKICAgIGluZGV4Q2FzdCBnIChpbmRleENhc3QgaCBhKSA9IGluZGV4Q2FzdCAoaC50cmFucyBnKSBhIDo9IGJ5CiAgY2FzZXMgaAogIGNhc2VzIGcKICByZmwKCi8tLSBUeXBlIHRyYW5zcG9ydCBjb21tdXRlcyB3aXRoIHRoZSBhY3R1YWwgZXhpc3RlbnRpYWwgY29uc3RydWN0b3IuIC0vCnRoZW9yZW0gaW5kZXhDYXN0X2V4cyB7YWxwaGEgOiBOYXQg4oaSIFR5cGUqfSBbRXhzUXVhbnRpZmllciBhbHBoYV0KICAgIHtuIG0gOiBOYXR9IChoIDogbiA9IG0pIChhIDogYWxwaGEgKG4gKyAxKSkgOgogICAgaW5kZXhDYXN0IGggKEV4c1F1YW50aWZpZXIuZXhzIGEpID0KICAgICAgRXhzUXVhbnRpZmllci5leHMgKGluZGV4Q2FzdCAoY29uZ3JBcmcgKGZ1biBrID0+IGsgKyAxKSBoKSBhKSA6PSBieQogIGNhc2VzIGgKICByZmwKCi8tLSBUaGUgZG9tYWluIGFyaXR5IGZvciB0aGUgaW5uZXItZmlyc3QgYW5kIG91dGVyLWZpcnN0IHZpZXdzIGlzIHRoZSBzYW1lLiAtLwp0aGVvcmVtIG91dGVyX2luZGV4X2VxIChuIGsgOiBOYXQpIDogbiArIChrICsgMSkgPSAobiArIDEpICsgayA6PQogIE5hdC5hZGRfcmlnaHRfY29tbSBuIGsgMQoKLy0tIEV4cG9zZSB0aGUgb3V0ZXIgYmluZGVyIG9mIHRoZSBleGFjdCBleGlzdGluZyBpbm5lci1maXJzdCBpdGVyYXRpb24uIC0vCnRoZW9yZW0gZXhzSXRyX291dGVyIHthbHBoYSA6IE5hdCDihpIgVHlwZSp9IFtFeHNRdWFudGlmaWVyIGFscGhhXSAoayA6IE5hdCkgOgogICAg4oiAIHtuIDogTmF0fSAoYSA6IGFscGhhIChuICsgKGsgKyAxKSkpLAogICAgICBleHNJdHIgKG4gOj0gbikgKGsgKyAxKSBhID0KICAgICAgICBFeHNRdWFudGlmaWVyLmV4cwogICAgICAgICAgKGV4c0l0ciAobiA6PSBuICsgMSkgayAoaW5kZXhDYXN0IChvdXRlcl9pbmRleF9lcSBuIGspIGEpKSA6PSBieQogIGluZHVjdGlvbiBrIHdpdGgKICB8IHplcm8gPT4KICAgICAgaW50cm8gbiBhCiAgICAgIHJmbAogIHwgc3VjYyBrIGloID0+CiAgICAgIGludHJvIG4gYQogICAgICBjaGFuZ2UgZXhzSXRyIChuIDo9IG4pIChrICsgMSkgKEV4c1F1YW50aWZpZXIuZXhzIGEpID0KICAgICAgICBFeHNRdWFudGlmaWVyLmV4cwogICAgICAgICAgKGV4c0l0ciAobiA6PSBuICsgMSkgKGsgKyAxKQogICAgICAgICAgICAoaW5kZXhDYXN0IChvdXRlcl9pbmRleF9lcSBuIChrICsgMSkpIGEpKQogICAgICBydyBbaWggKEV4c1F1YW50aWZpZXIuZXhzIGEpLCBpbmRleENhc3RfZXhzXQogICAgICByZmwKCi8tLSBDbG9zdXJlIGlzIGl0ZXJhdGlvbiBhdCB6ZXJvLCB3aXRoIGl0cyByZXF1aXJlZCBpbnB1dC1hcml0eSB0cmFuc3BvcnQuIC0vCnRoZW9yZW0gZXhzQ2xvc3VyZV9lcV9pdHIge2FscGhhIDogTmF0IOKGkiBUeXBlKn0gW0V4c1F1YW50aWZpZXIgYWxwaGFdIChrIDogTmF0KSA6CiAgICDiiIAgYSA6IGFscGhhIGssCiAgICAgIGV4c0Nsb3N1cmUgYSA9IGV4c0l0ciAobiA6PSAwKSBrIChpbmRleENhc3QgKE5hdC56ZXJvX2FkZCBrKS5zeW1tIGEpIDo9IGJ5CiAgaW5kdWN0aW9uIGsgd2l0aAogIHwgemVybyA9PgogICAgICBpbnRybyBhCiAgICAgIHJmbAogIHwgc3VjYyBrIGloID0+CiAgICAgIGludHJvIGEKICAgICAgY2hhbmdlIGV4c0Nsb3N1cmUgKEV4c1F1YW50aWZpZXIuZXhzIGEpID0KICAgICAgICBleHNJdHIgKG4gOj0gMCkgKGsgKyAxKSAoaW5kZXhDYXN0IChOYXQuemVyb19hZGQgKGsgKyAxKSkuc3ltbSBhKQogICAgICBydyBbaWggKEV4c1F1YW50aWZpZXIuZXhzIGEpLCBpbmRleENhc3RfZXhzXQogICAgICByZmwKCnZhcmlhYmxlIHtMIDogTGFuZ3VhZ2V9CgovLS0gVGhlIGFjdHVhbCBvbmUtYm91bmQtdmFyaWFibGUgYm9keSB1bmRlcm5lYXRoIGV4aXN0ZW50aWFsIGNsb3N1cmUuIC0vCmRlZiBvdXRlckJvZHkge3hpIDogVHlwZSp9IHtrIDogTmF0fSAoQSA6IFNlbWlmb3JtdWxhIEwgeGkgKGsgKyAxKSkgOgogICAgU2VtaWZvcm11bGEgTCB4aSAxIDo9CiAgZXhzSXRyIChuIDo9IDEpIGsgKGluZGV4Q2FzdCAoTmF0LmFkZF9jb21tIGsgMSkgQSkKCi8tLSBMaXRlcmFsIGZvcm11bGEgZXF1YWxpdHksIHdpdGggbm8gcGVybXV0YXRpb24gb2YgdGhlIG9yaWdpbmFsIGJvdW5kIHNsb3RzLiAtLwp0aGVvcmVtIGV4c0Nsb3N1cmVfZXFfb3V0ZXIge3hpIDogVHlwZSp9IHtrIDogTmF0fQogICAgKEEgOiBTZW1pZm9ybXVsYSBMIHhpIChrICsgMSkpIDoKICAgIGV4c0Nsb3N1cmUgQSA9IFNlbWlmb3JtdWxhLmV4cyAob3V0ZXJCb2R5IEEpIDo9IGJ5CiAgcncgW2V4c0Nsb3N1cmVfZXFfaXRyIChrICsgMSkgQSwgZXhzSXRyX291dGVyIGtdCiAgdW5mb2xkIG91dGVyQm9keQogIHJ3IFtpbmRleENhc3RfdHJhbnNdCiAgcmZsCgpuYW1lc3BhY2UgRXhwYW5zaW9uCgovLS0gRXhwb3NlIHRoZSBvdXRlciBjb25zdHJ1Y3RvciBvZiBhbiBhY3R1YWwgY2xvc3VyZSBleHBhbnNpb24uIC0vCmRlZiBvdXRlckNsb3N1cmUge2sgOiBOYXR9IHtBIDogU2VtaXByb3Bvc2l0aW9uIEwgKGsgKyAxKX0KICAgIChlIDogRXhwYW5zaW9uIEwgKGV4c0Nsb3N1cmUgQSkpIDoKICAgIEV4cGFuc2lvbiBMIChTZW1pZm9ybXVsYS5leHMgKG91dGVyQm9keSBBKSkgOj0KICBjYXN0IChleHNDbG9zdXJlX2VxX291dGVyIEEpIGUKCi8tLSBUaGUgb3V0ZXIgdmlldyByZXRhaW5zIHRoZSBpZGVudGljYWwgZmluaXRlIHJlYWRpbmcgYW5kIGFsbCBpdHMgYnJhbmNoZXMuIC0vCnRoZW9yZW0gb3V0ZXJDbG9zdXJlX3JlYWRpbmcge2sgOiBOYXR9IHtBIDogU2VtaXByb3Bvc2l0aW9uIEwgKGsgKyAxKX0KICAgIChlIDogRXhwYW5zaW9uIEwgKGV4c0Nsb3N1cmUgQSkpIDoKICAgIChvdXRlckNsb3N1cmUgZSkucmVhZGluZyA9IGUucmVhZGluZyA6PQogIGNhc3RfcmVhZGluZyAoZXhzQ2xvc3VyZV9lcV9vdXRlciBBKSBlCgovLS0gVGhlIG91dGVyIHZpZXcgcmV0YWlucyBncm91bmRuZXNzIG9mIGV2ZXJ5IG9yaWdpbmFsIHN0b3JlZCB3aXRuZXNzIGFuZCBhdG9tLiAtLwp0aGVvcmVtIG91dGVyQ2xvc3VyZV9ncm91bmQge2sgOiBOYXR9IHtBIDogU2VtaXByb3Bvc2l0aW9uIEwgKGsgKyAxKX0KICAgIChlIDogRXhwYW5zaW9uIEwgKGV4c0Nsb3N1cmUgQSkpIDoKICAgIEdyb3VuZCAob3V0ZXJDbG9zdXJlIGUpIOKGlCBHcm91bmQgZSA6PQogIGdyb3VuZF9jYXN0IChleHNDbG9zdXJlX2VxX291dGVyIEEpIGUKCmVuZCBFeHBhbnNpb24KZW5kIFBSQTI0My5IZXJicmFuZAo=', 'ExistentialClosureAudit.lean': 'bW9kdWxlCgppbXBvcnQgQ2hhbXBpb24uUFJBMjQzLlByb29mLkV4aXN0ZW50aWFsQ2xvc3VyZQoKI2NoZWNrIFBSQTI0My5IZXJicmFuZC5pbmRleENhc3RfdHJhbnMKI2NoZWNrIFBSQTI0My5IZXJicmFuZC5pbmRleENhc3RfZXhzCiNjaGVjayBQUkEyNDMuSGVyYnJhbmQub3V0ZXJfaW5kZXhfZXEKI2NoZWNrIFBSQTI0My5IZXJicmFuZC5leHNJdHJfb3V0ZXIKI2NoZWNrIFBSQTI0My5IZXJicmFuZC5leHNDbG9zdXJlX2VxX2l0cgojY2hlY2sgUFJBMjQzLkhlcmJyYW5kLmV4c0Nsb3N1cmVfZXFfb3V0ZXIKI2NoZWNrIFBSQTI0My5IZXJicmFuZC5FeHBhbnNpb24ub3V0ZXJDbG9zdXJlCiNjaGVjayBQUkEyNDMuSGVyYnJhbmQuRXhwYW5zaW9uLm91dGVyQ2xvc3VyZV9yZWFkaW5nCiNjaGVjayBQUkEyNDMuSGVyYnJhbmQuRXhwYW5zaW9uLm91dGVyQ2xvc3VyZV9ncm91bmQKCiNwcmludCBheGlvbXMgUFJBMjQzLkhlcmJyYW5kLmluZGV4Q2FzdF90cmFucwojcHJpbnQgYXhpb21zIFBSQTI0My5IZXJicmFuZC5pbmRleENhc3RfZXhzCiNwcmludCBheGlvbXMgUFJBMjQzLkhlcmJyYW5kLm91dGVyX2luZGV4X2VxCiNwcmludCBheGlvbXMgUFJBMjQzLkhlcmJyYW5kLmV4c0l0cl9vdXRlcgojcHJpbnQgYXhpb21zIFBSQTI0My5IZXJicmFuZC5leHNDbG9zdXJlX2VxX2l0cgojcHJpbnQgYXhpb21zIFBSQTI0My5IZXJicmFuZC5leHNDbG9zdXJlX2VxX291dGVyCiNwcmludCBheGlvbXMgUFJBMjQzLkhlcmJyYW5kLkV4cGFuc2lvbi5vdXRlckNsb3N1cmUKI3ByaW50IGF4aW9tcyBQUkEyNDMuSGVyYnJhbmQuRXhwYW5zaW9uLm91dGVyQ2xvc3VyZV9yZWFkaW5nCiNwcmludCBheGlvbXMgUFJBMjQzLkhlcmJyYW5kLkV4cGFuc2lvbi5vdXRlckNsb3N1cmVfZ3JvdW5kCg=='}
HASHES={'Champion/EFA303/Proof/NamedSubstitution.lean': 'c4461a58f1359e37cc61bb8ff882ce403664f305a2f2e39ae8ffb2edc4c42f19', 'NamedSubstitutionAudit.lean': 'eaf4e9e82ca667f7974e0d0900267b5e4cce4c1bb3f2aa430d0f780827b5862c', 'Champion/PRA243/Proof/ExistentialClosure.lean': '655db1e9abf6b0bf85c14b84220ab8633b08600a91df530b2e7f09e948ad9573', 'ExistentialClosureAudit.lean': '855fa2f6ae5aa879b1c4d537039dc9245bac70ac3f1c06106cc71a4ada374810'}

import base64
OUT=Path('C:/K215Proof/Champions20261113/next-lemmas38');OUT.mkdir(parents=True,exist_ok=True)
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
