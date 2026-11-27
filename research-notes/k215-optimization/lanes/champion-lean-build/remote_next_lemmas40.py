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

DATA={'Champion/K214/Semantic/NativeHead5.lean': 'bW9kdWxlCnB1YmxpYyBpbXBvcnQgQ2hhbXBpb24uSzIxNC5TZW1hbnRpYy5OdW1lcmljRW1pdHRlcgpwdWJsaWMgaW1wb3J0IE02LlNvdXJjZS5BWE1hY3JvCgovLSEKVGhlIGFjdHVhbCBuaW5ldGVlbiBBWCBhcml0aG1ldGljIG9wZXJhdGlvbnMgYXQgSzIxNCBzb3VyY2Ugb3JkaW5hbHMxNjc34oCTMTkwOC4KVGhleSBlbWl0IHRoZSBjaGFuZ2VkIGZpZnRoIGhlYWQgd2hpbGUgcHJlc2VydmluZyBldmVyeSBpbnB1dCByZWdpc3RlciBhbmQKc2F2aW5nIHRoZSB1bnJlc3RyaWN0ZWQgaW5jb21pbmcgdG9wLiBUaGlzIGlzIGFuIEFYTWFjcm8gZXhlY3V0aW9uIHRoZW9yZW07CnRoZSBwcmltaXRpdmUgcm93IGJpbmRpbmcgdG8gdGhlIGFjY2VwdGVkIHNvdXJjZSBhcnJheSByZW1haW5zIHNlcGFyYXRlLgotLwoKQFtleHBvc2VdIHB1YmxpYyBzZWN0aW9uCm5hbWVzcGFjZSBLMjE0Lk51bWVyaWMKCi8tLSBFeGFjdCBvcGVyYXRpb24gc2VxdWVuY2Ugb2YgdGhlIGFjY2VwdGVkIEg1IHNlZ21lbnQsIGluIGV4ZWN1dGlvbiBvcmRlci4gLS8KZGVmIG5hdGl2ZUhlYWQ1UHJvZ3JhbSA6IExpc3QgTTYuU291cmNlLkFYTWFjcm8uT3AgOj0KICBbLnB1c2gsIC5jb3B5SCwgLnB1c2gsIC5jb3B5RCwgLmNvbnMsIC5pbmNULCAuaW5jVCwgLmluY1QsCiAgIC5wdXNoLCAuaW5jVCwgLmNvbnMsIC5wdXNoLCAuY29weUgsIC5jb25zLCAuaW5jVCwgLmluY1QsCiAgIC5wdXNoLCAuaW5jVCwgLmNvbnNdCgp0aGVvcmVtIG5hdGl2ZUhlYWQ1UHJvZ3JhbV9sZW5ndGggOiBuYXRpdmVIZWFkNVByb2dyYW0ubGVuZ3RoID0gMTkgOj0gcmZsCgovLS0gRXhhY3QgSDUgYXJpdGhtZXRpYyBleGVjdXRpb24sIHdpdGggbm8gYXNzdW1wdGlvbnMgb24gcmVnaXN0ZXJzIG9yIHN0YWNrLiAtLwp0aGVvcmVtIG5hdGl2ZUhlYWQ1X2VmZmVjdCAocyA6IE02LlNvdXJjZS5BWE1hY3JvLlN0b3JlKSA6CiAgICBNNi5Tb3VyY2UuQVhNYWNyby5ydW4gbmF0aXZlSGVhZDVQcm9ncmFtIHMgPQogICAgICBzb21lIHtzIHdpdGggdCA6PSBuYXRpdmVIZWFkNSBzLmQgcy5oLCBzdGFjayA6PSBzLnQgOjogcy5zdGFja30gOj0gYnkKICBzaW1wIG9ubHkgW25hdGl2ZUhlYWQ1UHJvZ3JhbSwgTTYuU291cmNlLkFYTWFjcm8ucnVuLCBNNi5Tb3VyY2UuQVhNYWNyby5leGVjLAogICAgT3B0aW9uLmJpbmRfc29tZSwgTTYuU291cmNlLkFYQ29kZS53aW0sIE02LlNvdXJjZS5DYW50b3IuaW1wbGljYXRpb24sCiAgICBuYXRpdmVIZWFkNSwgUEExOTYuTG9naWMud2V4LCBQQTE5Ni5Mb2dpYy53biwgUEExOTYuTG9naWMud2FsLAogICAgUEExOTYuTG9naWMud2VxLCBQQTE5Ni5Mb2dpYy53aW0sIE5hdC56ZXJvX2FkZCwgTmF0LmFkZF9hc3NvY10KCmVuZCBLMjE0Lk51bWVyaWMNCg==', 'Champion/K214/Semantic/NativeHead5Audit.lean': 'bW9kdWxlCnB1YmxpYyBpbXBvcnQgQ2hhbXBpb24uSzIxNC5TZW1hbnRpYy5OYXRpdmVIZWFkNQpwdWJsaWMgc2VjdGlvbgoKI3ByaW50IGF4aW9tcyBLMjE0Lk51bWVyaWMubmF0aXZlSGVhZDVfZWZmZWN0CgpleGFtcGxlICh0IGEgZCBoIGwgOiBOYXQpIChzdGFjayA6IExpc3QgTmF0KSA6CiAgICBNNi5Tb3VyY2UuQVhNYWNyby5ydW4gSzIxNC5OdW1lcmljLm5hdGl2ZUhlYWQ1UHJvZ3JhbSDin6h0LGEsZCxoLGwsc3RhY2vin6kgPQogICAgICBzb21lIOKfqFBBMTk2LkxvZ2ljLndleCBoIChQQTE5Ni5Mb2dpYy53ZXEgaCBkKSxhLGQsaCxsLHQ6OnN0YWNr4p+pIDo9CiAgSzIxNC5OdW1lcmljLm5hdGl2ZUhlYWQ1X2VmZmVjdCDin6h0LGEsZCxoLGwsc3RhY2vin6kNCg==', 'Champion/EFA303/Proof/NamedSubstitution.lean': 'bW9kdWxlDQpwdWJsaWMgaW1wb3J0IENoYW1waW9uLkVGQTMwMy5NZWFuaW5nDQoNCi8tIQ0KU3RydWN0dXJhbCBzdWJzdGl0dXRpb24gaWRlbnRpdGllcyBmb3IgdGhlIGV4YWN0IGZyb3plbiBuYW1lZCBFRkExIHN5bnRheC4NClNvdXJjZTogcmV2aWV3L2VmYTEtYWxwaGEtc3Vic3RpdHV0aW9uLXNvdXJjZS50eHQsIHNlY3Rpb24gMS4NClRoZSBwYXJ0aWFsIHN1YnN0aXR1dGlvbiBmdW5jdGlvbiBhbmQgYWxsIHNvdXJjZS1mYWNpbmcgZGVmaW5pdGlvbnMgcmVtYWluIHVuY2hhbmdlZC4NCi0vDQoNCnB1YmxpYyBzZWN0aW9uDQpuYW1lc3BhY2UgRUZBMS5TeW50YXgNCg0KLy0tIEEgbmFtZSBhYnNlbnQgZnJvbSB0aGUgbGl0ZXJhbCBzdXBwb3J0IGxpc3QgZmFpbHMgaXRzIEJvb2xlYW4gbWVtYmVyc2hpcCB0ZXN0LiAtLw0KdGhlb3JlbSBoYXNOYXRfZmFsc2Vfb2Zfbm90X21lbSAoeCA6IE5hdCkgKHhzIDogTGlzdCBOYXQpIChoIDogeCDiiIkgeHMpIDoNCiAgICBoYXNOYXQgeCB4cyA9IGZhbHNlIDo9IGJ5DQogIGluZHVjdGlvbiB4cyB3aXRoDQogIHwgbmlsID0+IHJmbA0KICB8IGNvbnMgeSB5cyBpaCA9Pg0KICAgICAgaGF2ZSBobmUgOiB4IOKJoCB5IDo9IExpc3QubmVfb2Zfbm90X21lbV9jb25zIGgNCiAgICAgIGhhdmUgaGIgOiAoeCA9PSB5KSA9IGZhbHNlIDo9DQogICAgICAgIEJvb2wuZXFfZmFsc2VfaWZmLm1wciAoZnVuIGh0ID0+IGhuZSAoZXFfb2ZfYmVxIGh0KSkNCiAgICAgIHJ3IFtoYXNOYXQsIGhiLCBpaCAoTGlzdC5ub3RfbWVtX29mX25vdF9tZW1fY29ucyBoKV0NCiAgICAgIHJmbA0KDQovLS0gUmVwbGFjaW5nIGEgdmFyaWFibGUgYnkgaXRzZWxmIGxlYXZlcyBldmVyeSB0ZXJtIHVuY2hhbmdlZC4gLS8NCnRoZW9yZW0gc3Vic3RUZXJtX3NlbGYgKHQgOiBUZXJtKSAoeCA6IE5hdCkgOg0KICAgIHN1YnN0VGVybSB0IHggKC52YXIgeCkgPSB0IDo9IGJ5DQogIGluZHVjdGlvbiB0IHdpdGgNCiAgfCB6ZXJvID0+IHJmbA0KICB8IHZhciBpID0+DQogICAgICBieV9jYXNlcyBoIDogaSA9IHgNCiAgICAgIMK3IHN1YnN0IGkNCiAgICAgICAgc2ltcCBvbmx5IFtzdWJzdFRlcm0sIGl0ZV9zZWxmXQ0KICAgICAgwrcgc2ltcCBvbmx5IFtzdWJzdFRlcm0sIGl0ZV9lcV9yaWdodCBoXQ0KICB8IHN1Y2MgYSBpaCA9PiBzaW1wIG9ubHkgW3N1YnN0VGVybSwgaWhdDQogIHwgYWRkIGEgYiBpaGEgaWhiID0+IHNpbXAgb25seSBbc3Vic3RUZXJtLCBpaGEsIGloYl0NCiAgfCBtdWwgYSBiIGloYSBpaGIgPT4gc2ltcCBvbmx5IFtzdWJzdFRlcm0sIGloYSwgaWhiXQ0KICB8IHBvdyBhIGIgaWhhIGloYiA9PiBzaW1wIG9ubHkgW3N1YnN0VGVybSwgaWhhLCBpaGJdDQoNCnByaXZhdGUgdGhlb3JlbSBub3RfbWVtX2xlZnQge3ggOiBOYXR9IHt4cyB5cyA6IExpc3QgTmF0fQ0KICAgIChoIDogeCDiiIkgeHMgKysgeXMpIDogeCDiiIkgeHMgOj0NCiAgZnVuIGh4ID0+IGggKExpc3QubWVtX2FwcGVuZC5tcHIgKE9yLmlubCBoeCkpDQoNCnByaXZhdGUgdGhlb3JlbSBub3RfbWVtX3JpZ2h0IHt4IDogTmF0fSB7eHMgeXMgOiBMaXN0IE5hdH0NCiAgICAoaCA6IHgg4oiJIHhzICsrIHlzKSA6IHgg4oiJIHlzIDo9DQogIGZ1biBoeCA9PiBoIChMaXN0Lm1lbV9hcHBlbmQubXByIChPci5pbnIgaHgpKQ0KDQovLS0gU3Vic3RpdHV0aW9uIGNhbm5vdCBjaGFuZ2UgYSB0ZXJtIGluIHdoaWNoIGl0cyByZXBsYWNlZCBuYW1lIGlzIGFic2VudC4gLS8NCnRoZW9yZW0gc3Vic3RUZXJtX2VxX29mX25vdF9tZW0gKHQgOiBUZXJtKSAoeCA6IE5hdCkgKHUgOiBUZXJtKQ0KICAgIChoIDogeCDiiIkgdGVybVZhcnMgdCkgOiBzdWJzdFRlcm0gdCB4IHUgPSB0IDo9IGJ5DQogIGluZHVjdGlvbiB0IHdpdGgNCiAgfCB6ZXJvID0+IHJmbA0KICB8IHZhciBpID0+DQogICAgICBoYXZlIGhuZSA6IGkg4omgIHggOj0gYnkNCiAgICAgICAgaW50cm8gaGkNCiAgICAgICAgc3Vic3QgaQ0KICAgICAgICBleGFjdCBoIChMaXN0Lm1lbV9zaW5nbGV0b25fc2VsZiB4KQ0KICAgICAgc2ltcCBvbmx5IFtzdWJzdFRlcm0sIGl0ZV9lcV9yaWdodCBobmVdDQogIHwgc3VjYyBhIGloID0+IGV4YWN0IGNvbmdyQXJnIFRlcm0uc3VjYyAoaWggaCkNCiAgfCBhZGQgYSBiIGloYSBpaGIgPT4NCiAgICAgIHNpbXAgb25seSBbc3Vic3RUZXJtLCBpaGEgKG5vdF9tZW1fbGVmdCBoKSwgaWhiIChub3RfbWVtX3JpZ2h0IGgpXQ0KICB8IG11bCBhIGIgaWhhIGloYiA9Pg0KICAgICAgc2ltcCBvbmx5IFtzdWJzdFRlcm0sIGloYSAobm90X21lbV9sZWZ0IGgpLCBpaGIgKG5vdF9tZW1fcmlnaHQgaCldDQogIHwgcG93IGEgYiBpaGEgaWhiID0+DQogICAgICBzaW1wIG9ubHkgW3N1YnN0VGVybSwgaWhhIChub3RfbWVtX2xlZnQgaCksIGloYiAobm90X21lbV9yaWdodCBoKV0NCg0KLy0tIFJlcGxhY2luZyBhIHZhcmlhYmxlIGJ5IGl0c2VsZiBhbHdheXMgc3VjY2VlZHMsIGluY2x1ZGluZyB1bmRlciBzaGFkb3dpbmcuIC0vDQp0aGVvcmVtIHN1YnN0X3NlbGYgKGEgOiBGb3JtdWxhKSAoeCA6IE5hdCkgOg0KICAgIHN1YnN0PyBhIHggKC52YXIgeCkgPSBzb21lIGEgOj0gYnkNCiAgaW5kdWN0aW9uIGEgd2l0aA0KICB8IGZhbHN1bSA9PiByZmwNCiAgfCBlcSB0IHUgPT4gc2ltcCBvbmx5IFtzdWJzdD8sIHN1YnN0VGVybV9zZWxmXQ0KICB8IGx0IHQgdSA9PiBzaW1wIG9ubHkgW3N1YnN0Pywgc3Vic3RUZXJtX3NlbGZdDQogIHwgaW1wIGEgYiBpaGEgaWhiID0+DQogICAgICBzaW1wIG9ubHkgW3N1YnN0PywgaWhhLCBpaGJdDQogICAgICByZmwNCiAgfCBhbGwgaSBhIGloID0+DQogICAgICBieV9jYXNlcyBoIDogaSA9IHgNCiAgICAgIMK3IHN1YnN0IGkNCiAgICAgICAgc2ltcCBvbmx5IFtzdWJzdD8sIGJlcV9zZWxmX2VxX3RydWUsIEJvb2wudHJ1ZV9vciwgaXRlX3RydWVdDQogICAgICDCtyBoYXZlIGhiIDogaGFzTmF0IGkgKHRlcm1WYXJzICgudmFyIHgpKSA9IGZhbHNlIDo9DQogICAgICAgICAgaGFzTmF0X2ZhbHNlX29mX25vdF9tZW0gaSBbeF0gKGJ5DQogICAgICAgICAgICBzaW1wYSBvbmx5IFtMaXN0Lm1lbV9zaW5nbGV0b25dIHVzaW5nIGgpDQogICAgICAgIHNpbXAgb25seSBbc3Vic3Q/LCBoYiwgQm9vbC5mYWxzZV9lcV90cnVlLCBpdGVfZmFsc2UsIGloXQ0KICAgICAgICBzcGxpdCA8Oz4gcmZsDQoNCi8tLSBBIHN1YnN0aXR1dGlvbiBmb3IgYSBub24tZnJlZSBuYW1lIHN1Y2NlZWRzIHdpdGggdGhlIGV4YWN0IG9yaWdpbmFsIGZvcm11bGEuIC0vDQp0aGVvcmVtIHN1YnN0X2VxX29mX25vdF9mcmVlIChhIDogRm9ybXVsYSkgKHggOiBOYXQpICh1IDogVGVybSkNCiAgICAoaCA6IHgg4oiJIGZyZWVWYXJzIGEpIDogc3Vic3Q/IGEgeCB1ID0gc29tZSBhIDo9IGJ5DQogIGluZHVjdGlvbiBhIHdpdGgNCiAgfCBmYWxzdW0gPT4gcmZsDQogIHwgZXEgdCB2ID0+DQogICAgICBzaW1wIG9ubHkgW3N1YnN0Pywgc3Vic3RUZXJtX2VxX29mX25vdF9tZW0gdCB4IHUgKG5vdF9tZW1fbGVmdCBoKSwNCiAgICAgICAgc3Vic3RUZXJtX2VxX29mX25vdF9tZW0gdiB4IHUgKG5vdF9tZW1fcmlnaHQgaCldDQogIHwgbHQgdCB2ID0+DQogICAgICBzaW1wIG9ubHkgW3N1YnN0Pywgc3Vic3RUZXJtX2VxX29mX25vdF9tZW0gdCB4IHUgKG5vdF9tZW1fbGVmdCBoKSwNCiAgICAgICAgc3Vic3RUZXJtX2VxX29mX25vdF9tZW0gdiB4IHUgKG5vdF9tZW1fcmlnaHQgaCldDQogIHwgaW1wIGEgYiBpaGEgaWhiID0+DQogICAgICBzaW1wIG9ubHkgW3N1YnN0PywgaWhhIChub3RfbWVtX2xlZnQgaCksIGloYiAobm90X21lbV9yaWdodCBoKV0NCiAgICAgIHJmbA0KICB8IGFsbCBpIGEgXyA9Pg0KICAgICAgYnlfY2FzZXMgaGkgOiBpID0geA0KICAgICAgwrcgc3Vic3QgaQ0KICAgICAgICBzaW1wIG9ubHkgW3N1YnN0PywgYmVxX3NlbGZfZXFfdHJ1ZSwgQm9vbC50cnVlX29yLCBpdGVfdHJ1ZV0NCiAgICAgIMK3IGhhdmUgaHggOiB4IOKIiSBmcmVlVmFycyBhIDo9IGJ5DQogICAgICAgICAgaW50cm8gaHgNCiAgICAgICAgICBhcHBseSBoDQogICAgICAgICAgZXhhY3QgTGlzdC5tZW1fZmlsdGVyLm1wciDin6hoeCwgYnkNCiAgICAgICAgICAgIHNpbXBhIG9ubHkgW2JuZV9pZmZfbmVdIHVzaW5nIE5lLnN5bW0gaGnin6kNCiAgICAgICAgaGF2ZSBoYiA6PSBoYXNOYXRfZmFsc2Vfb2Zfbm90X21lbSB4IChmcmVlVmFycyBhKSBoeA0KICAgICAgICBzaW1wIG9ubHkgW3N1YnN0PywgaGIsIEJvb2wubm90X2ZhbHNlLCBCb29sLm9yX3RydWUsIGl0ZV90cnVlXQ0KDQplbmQgRUZBMS5TeW50YXgNCg==', 'NamedSubstitutionAudit.lean': 'bW9kdWxlDQpwdWJsaWMgaW1wb3J0IENoYW1waW9uLkVGQTMwMy5Qcm9vZi5OYW1lZFN1YnN0aXR1dGlvbg0KDQojcHJpbnQgYXhpb21zIEVGQTEuU3ludGF4Lmhhc05hdF9mYWxzZV9vZl9ub3RfbWVtDQojcHJpbnQgYXhpb21zIEVGQTEuU3ludGF4LnN1YnN0VGVybV9zZWxmDQojcHJpbnQgYXhpb21zIEVGQTEuU3ludGF4LnN1YnN0VGVybV9lcV9vZl9ub3RfbWVtDQojcHJpbnQgYXhpb21zIEVGQTEuU3ludGF4LnN1YnN0X3NlbGYNCiNwcmludCBheGlvbXMgRUZBMS5TeW50YXguc3Vic3RfZXFfb2Zfbm90X2ZyZWUNCg=='}
HASHES={'Champion/K214/Semantic/NativeHead5.lean': '055f2d32076075dc3c5b68e38f223d11597b666ed605ea5e33f441b429b181df', 'Champion/K214/Semantic/NativeHead5Audit.lean': 'ce01e689a4400dab5cf5f37edcc5ac250b1990542cb8e7b2ffddc79334605b2b', 'Champion/EFA303/Proof/NamedSubstitution.lean': '49d9cbdfc70cdfca5deb604aec0d594f94ac9ae93b003b7e5ac4578ec0230293', 'NamedSubstitutionAudit.lean': 'eaf4e9e82ca667f7974e0d0900267b5e4cce4c1bb3f2aa430d0f780827b5862c'}

import base64
OUT=Path('C:/K215Proof/Champions20261113/next-lemmas40');OUT.mkdir(parents=True,exist_ok=True)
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
