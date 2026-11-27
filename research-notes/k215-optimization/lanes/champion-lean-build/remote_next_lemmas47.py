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

DATA={'Champion/K214/Source/Head5Equality.lean': 'bW9kdWxlCnB1YmxpYyBpbXBvcnQgQ2hhbXBpb24uSzIxNC5Tb3VyY2UuSGVhZDVQcmVmaXgKcHVibGljIGltcG9ydCBQQTE5Ni5Mb2dpYy5CYXNpYwoKLy0hCkFjdHVhbCBLMjE0IHNvdXJjZSBleGVjdXRpb24gdGhyb3VnaCB0aGUgZXF1YWxpdHkgc3VidGVybSBvZiBINS4gVGhpcyBleHRlbmRzCnRoZSBhY2NlcHRlZCBmaXJzdCB0d28gbWFjcm9zIGJ5IDU2IGxpdGVyYWwgcm93czogcHVzaCwgY29weS1ELCBjb25zLCBhbmQgdGhyZWUKaW5jcmVtZW50cy4gVGhlIHNvdXJjZSBhcnJheSBhbmQgcHJldmlvdXNseSBjaGVja2VkIGludGVydmFsIHJlbWFpbiB1bmNoYW5nZWQuCi0vCgpAW2V4cG9zZV0gcHVibGljIHNlY3Rpb24KbmFtZXNwYWNlIEsyMTQuU291cmNlCm9wZW4gTTYuU291cmNlCgp0aGVvcmVtIGhlYWQ1X2VxdWFsaXR5X3B1c2hfYm91bmQgOiBBWFB1c2hQYXJhbS5Cb3VuZCBQcm9ncmFtLnNpdGVzIDE2NzggOj0gYnkKICB1bmZvbGQgQVhQdXNoUGFyYW0uQm91bmQKICBzaW1wIG9ubHkgW1Byb2dyYW0ucmVzb2x2ZV90cmVlXQogIGRlY2lkZSAra2VybmVsCgp0aGVvcmVtIGhlYWQ1X2VxdWFsaXR5X2NvcHlEX2JvdW5kIDogQ29weVRvVC5Cb3VuZCBQcm9ncmFtLnNpdGVzIDQgMTcyMiA6PSBieQogIHVuZm9sZCBDb3B5VG9ULkJvdW5kCiAgc2ltcCBvbmx5IFtQcm9ncmFtLnJlc29sdmVfdHJlZV0KICBkZWNpZGUgK2tlcm5lbAoKdGhlb3JlbSBoZWFkNV9lcXVhbGl0eV91bnBhaXJfYm91bmQgOiBVbnBhaXJQYXJ0aWFsLkJvdW5kIFByb2dyYW0uc2l0ZXMgMTcyOSA6PSBieQogIHVuZm9sZCBVbnBhaXJQYXJ0aWFsLkJvdW5kCiAgc2ltcCBvbmx5IFtQcm9ncmFtLnJlc29sdmVfdHJlZV0KICBkZWNpZGUgK2tlcm5lbAoKdGhlb3JlbSBoZWFkNV9lcXVhbGl0eV9wYWlyX2JvdW5kIDogQVhQYWlyLkJvdW5kIFByb2dyYW0uc2l0ZXMgMTcwOSA6PSBieQogIHVuZm9sZCBBWFBhaXIuQm91bmQKICBzaW1wIG9ubHkgW1Byb2dyYW0ucmVzb2x2ZV90cmVlXQogIGRlY2lkZSAra2VybmVsCgp0aGVvcmVtIGhlYWQ1X2VxdWFsaXR5X3RpbWVzNF9ib3VuZCA6IEFYVGltZXM0LkJvdW5kIFByb2dyYW0uc2l0ZXMgMTc1MCA6PSBieQogIHVuZm9sZCBBWFRpbWVzNC5Cb3VuZAogIHNpbXAgb25seSBbUHJvZ3JhbS5yZXNvbHZlX3RyZWVdCiAgZGVjaWRlICtrZXJuZWwKCnRoZW9yZW0gaGVhZDVfZXF1YWxpdHlfaW5jMF9ib3VuZCA6CiAgICByZXNvbHZlQXQgUHJvZ3JhbS5zaXRlcyAxNzU2ID0gc29tZSAoLmluYyAxIChzb21lIDE3NTcpKSA6PSBieQogIHJ3IFtQcm9ncmFtLnJlc29sdmVfdHJlZV0KICBkZWNpZGUgK2tlcm5lbAoKdGhlb3JlbSBoZWFkNV9lcXVhbGl0eV9pbmMxX2JvdW5kIDoKICAgIHJlc29sdmVBdCBQcm9ncmFtLnNpdGVzIDE3NTcgPSBzb21lICguaW5jIDEgKHNvbWUgMTc1OCkpIDo9IGJ5CiAgcncgW1Byb2dyYW0ucmVzb2x2ZV90cmVlXQogIGRlY2lkZSAra2VybmVsCgp0aGVvcmVtIGhlYWQ1X2VxdWFsaXR5X2luYzJfYm91bmQgOgogICAgcmVzb2x2ZUF0IFByb2dyYW0uc2l0ZXMgMTc1OCA9IHNvbWUgKC5pbmMgMSAoc29tZSAxNzU5KSkgOj0gYnkKICBydyBbUHJvZ3JhbS5yZXNvbHZlX3RyZWVdCiAgZGVjaWRlICtrZXJuZWwKCnRoZW9yZW0gaGVhZDVfZXF1YWxpdHlfcHVzaCA6IEFYTWFjcm8uUmVhbGl6ZXMgUHJvZ3JhbS5zaXRlcyAucHVzaCAxNzAzIDE3MjIgOj0KICBBWE1hY3JvLnB1c2hfcmVhbGl6ZXMgaGVhZDVfZXF1YWxpdHlfcHVzaF9ib3VuZAoKdGhlb3JlbSBoZWFkNV9lcXVhbGl0eV9jb3B5RCA6IEFYTWFjcm8uUmVhbGl6ZXMgUHJvZ3JhbS5zaXRlcyAuY29weUQgMTcyMiAxNzI5IDo9CiAgQVhNYWNyby5jb3B5RF9yZWFsaXplcyBoZWFkNV9lcXVhbGl0eV9jb3B5RF9ib3VuZAoKdGhlb3JlbSBoZWFkNV9lcXVhbGl0eV9jb25zIDogQVhNYWNyby5SZWFsaXplcyBQcm9ncmFtLnNpdGVzIC5jb25zIDE3MjkgMTc1NiA6PQogIEFYTWFjcm8uY29uc19yZWFsaXplcyBoZWFkNV9lcXVhbGl0eV91bnBhaXJfYm91bmQgaGVhZDVfZXF1YWxpdHlfcGFpcl9ib3VuZAogICAgaGVhZDVfZXF1YWxpdHlfdGltZXM0X2JvdW5kCgp0aGVvcmVtIGhlYWQ1X2VxdWFsaXR5X2luYzAgOiBBWE1hY3JvLlJlYWxpemVzIFByb2dyYW0uc2l0ZXMgLmluY1QgMTc1NiAxNzU3IDo9CiAgQVhNYWNyby5pbmNfcmVhbGl6ZXMgaGVhZDVfZXF1YWxpdHlfaW5jMF9ib3VuZAoKdGhlb3JlbSBoZWFkNV9lcXVhbGl0eV9pbmMxIDogQVhNYWNyby5SZWFsaXplcyBQcm9ncmFtLnNpdGVzIC5pbmNUIDE3NTcgMTc1OCA6PQogIEFYTWFjcm8uaW5jX3JlYWxpemVzIGhlYWQ1X2VxdWFsaXR5X2luYzFfYm91bmQKCnRoZW9yZW0gaGVhZDVfZXF1YWxpdHlfaW5jMiA6IEFYTWFjcm8uUmVhbGl6ZXMgUHJvZ3JhbS5zaXRlcyAuaW5jVCAxNzU4IDE3NTkgOj0KICBBWE1hY3JvLmluY19yZWFsaXplcyBoZWFkNV9lcXVhbGl0eV9pbmMyX2JvdW5kCgovLS0gVGhlIGV4YWN0IGZpcnN0IGVpZ2h0IG1hY3JvcyBvZiBINSwgZWFjaCBzdXBwbGllZCBieSBpdHMgcHJpbWl0aXZlIHByb29mLiAtLwp0aGVvcmVtIGhlYWQ1X2VxdWFsaXR5X3BsYW4gOgogICAgQVhNYWNyby5QbGFuIFByb2dyYW0uc2l0ZXMgMTY3NyAxNzU5CiAgICAgIFsucHVzaCwgLmNvcHlILCAucHVzaCwgLmNvcHlELCAuY29ucywgLmluY1QsIC5pbmNULCAuaW5jVF0gOj0KICAuY29ucyBoZWFkNV9wdXNoICguY29ucyBoZWFkNV9jb3B5SAogICAgKC5jb25zIGhlYWQ1X2VxdWFsaXR5X3B1c2ggKC5jb25zIGhlYWQ1X2VxdWFsaXR5X2NvcHlECiAgICAgICguY29ucyBoZWFkNV9lcXVhbGl0eV9jb25zICguY29ucyBoZWFkNV9lcXVhbGl0eV9pbmMwCiAgICAgICAgKC5jb25zIGhlYWQ1X2VxdWFsaXR5X2luYzEgKC5jb25zIGhlYWQ1X2VxdWFsaXR5X2luYzIgKC5uaWwgMTc1OSkpKSkpKSkpCgovLS0gRXF1YWxpdHkgY29kZSBFKEgsRCksIHJldGFpbmluZyB0aGUgaW5jb21pbmcgdG9wIGJlbmVhdGggaXQuIC0vCnRoZW9yZW0gaGVhZDVfZXF1YWxpdHlfc3RlcHMgKHMgOiBBWE1hY3JvLlN0b3JlKSAoYm90dG9tIDogTmF0KSAoZnJhbWUgOiBSZWdpc3RlcnMpIDoKICAgIOKIgyBuLCBTdGVwcyBQcm9ncmFtLnNpdGVzIG4gKEFYTWFjcm8uY29uZmlnQXQgMTY3NyBzIGJvdHRvbSBmcmFtZSkKICAgICAgKEFYTWFjcm8uY29uZmlnQXQgMTc1OQogICAgICAgIHtzIHdpdGggdCA6PSBQQTE5Ni5Mb2dpYy53ZXEgcy5oIHMuZCwgc3RhY2sgOj0gcy50IDo6IHMuc3RhY2t9IGJvdHRvbSBmcmFtZSkgOj0gYnkKICBoYXZlIGhlIDogQVhNYWNyby5ydW4KICAgICAgWy5wdXNoLCAuY29weUgsIC5wdXNoLCAuY29weUQsIC5jb25zLCAuaW5jVCwgLmluY1QsIC5pbmNUXSBzID0KICAgICAgc29tZSB7cyB3aXRoIHQgOj0gUEExOTYuTG9naWMud2VxIHMuaCBzLmQsIHN0YWNrIDo9IHMudCA6OiBzLnN0YWNrfSA6PSBieQogICAgc2ltcCBvbmx5IFtBWE1hY3JvLnJ1biwgQVhNYWNyby5leGVjLCBPcHRpb24uYmluZF9zb21lLCBBWENvZGUud2ltLAogICAgICBDYW50b3IuaW1wbGljYXRpb24sIFBBMTk2LkxvZ2ljLndlcSwgTmF0Lnplcm9fYWRkLCBOYXQuYWRkX2Fzc29jXQogIGV4YWN0IEFYTWFjcm8uUGxhbi5zb3VuZCBoZWFkNV9lcXVhbGl0eV9wbGFuIHMKICAgIHtzIHdpdGggdCA6PSBQQTE5Ni5Mb2dpYy53ZXEgcy5oIHMuZCwgc3RhY2sgOj0gcy50IDo6IHMuc3RhY2t9IGhlIGJvdHRvbSBmcmFtZQoKZW5kIEsyMTQuU291cmNlCg==', 'Champion/K214/Source/Head5EqualityAudit.lean': 'bW9kdWxlCnB1YmxpYyBpbXBvcnQgQ2hhbXBpb24uSzIxNC5Tb3VyY2UuSGVhZDVFcXVhbGl0eQoKQFtleHBvc2VdIHB1YmxpYyBzZWN0aW9uCm9wZW4gTTYuU291cmNlCgojcHJpbnQgYXhpb21zIEsyMTQuU291cmNlLmhlYWQ1X2VxdWFsaXR5X3B1c2hfYm91bmQKI3ByaW50IGF4aW9tcyBLMjE0LlNvdXJjZS5oZWFkNV9lcXVhbGl0eV9jb3B5RF9ib3VuZAojcHJpbnQgYXhpb21zIEsyMTQuU291cmNlLmhlYWQ1X2VxdWFsaXR5X3VucGFpcl9ib3VuZAojcHJpbnQgYXhpb21zIEsyMTQuU291cmNlLmhlYWQ1X2VxdWFsaXR5X3BhaXJfYm91bmQKI3ByaW50IGF4aW9tcyBLMjE0LlNvdXJjZS5oZWFkNV9lcXVhbGl0eV90aW1lczRfYm91bmQKI3ByaW50IGF4aW9tcyBLMjE0LlNvdXJjZS5oZWFkNV9lcXVhbGl0eV9jb25zCiNwcmludCBheGlvbXMgSzIxNC5Tb3VyY2UuaGVhZDVfZXF1YWxpdHlfcGxhbgojcHJpbnQgYXhpb21zIEsyMTQuU291cmNlLmhlYWQ1X2VxdWFsaXR5X3N0ZXBzCgpleGFtcGxlICh0IGEgZCBoIGwgYm90dG9tIDogTmF0KSAoc3RhY2sgOiBMaXN0IE5hdCkgKGZyYW1lIDogUmVnaXN0ZXJzKSA6CiAgICDiiIMgbiwgU3RlcHMgSzIxNC5Tb3VyY2UuUHJvZ3JhbS5zaXRlcyBuCiAgICAgIChBWE1hY3JvLmNvbmZpZ0F0IDE2Nzcg4p+odCwgYSwgZCwgaCwgbCwgc3RhY2vin6kgYm90dG9tIGZyYW1lKQogICAgICAoQVhNYWNyby5jb25maWdBdCAxNzU5IOKfqDQgKiBDYW50b3IucGFpciBoIGQgKyAzLCBhLCBkLCBoLCBsLCB0IDo6IHN0YWNr4p+pIGJvdHRvbSBmcmFtZSkgOj0KICBLMjE0LlNvdXJjZS5oZWFkNV9lcXVhbGl0eV9zdGVwcyDin6h0LCBhLCBkLCBoLCBsLCBzdGFja+KfqSBib3R0b20gZnJhbWUK', 'Champion/EFA303/Proof/FormulaRenamingFreshness.lean': 'bW9kdWxlDQpwdWJsaWMgaW1wb3J0IENoYW1waW9uLkVGQTMwMy5Qcm9vZi5GcmVzaEZvcm11bGFTdWJzdGl0dXRpb24NCnB1YmxpYyBpbXBvcnQgQ2hhbXBpb24uRUZBMzAzLlByb29mLkZyZXNoVGVybVJlbmFtaW5nDQoNCi8tIQ0KVGhlIGZvcm11bGEgRlJFU0ggcHJvcGVydHkgZnJvbSB0aGUgZXhhY3Qgc291cmNlJ3Mgc3VjY2Vzc2Z1bCBzdWJzdGl0dXRpb24uDQpTb3VyY2U6IHJldmlldy9lZmExLWFscGhhLXN1YnN0aXR1dGlvbi1zb3VyY2UudHh0LCBzZWN0aW9uIDEuDQpUaGUgZmluYWwgZXhpc3RlbmNlIHRoZW9yZW0gY29uc3VtZXMgdGhlIGFscmVhZHkgcHJvdmVkIGZyZXNoLXN1Y2Nlc3MgcmVzdWx0Lg0KLS8NCg0KcHVibGljIHNlY3Rpb24NCm5hbWVzcGFjZSBFRkExLlN5bnRheA0KDQpwcml2YXRlIHRoZW9yZW0gbm90X21lbV9vZl9oYXNOYXRfZmFsc2UgKHggOiBOYXQpICh4cyA6IExpc3QgTmF0KQ0KICAgIChoIDogaGFzTmF0IHggeHMgPSBmYWxzZSkgOiB4IOKIiSB4cyA6PSBieQ0KICBpbmR1Y3Rpb24geHMgd2l0aA0KICB8IG5pbCA9PiBleGFjdCBMaXN0Lm5vdF9tZW1fbmlsDQogIHwgY29ucyB5IHlzIGloID0+DQogICAgICBoYXZlIGhzIDogKHggPT0geSkgPSBmYWxzZSDiiKcgaGFzTmF0IHggeXMgPSBmYWxzZSA6PQ0KICAgICAgICBCb29sLm9yX2VxX2ZhbHNlX2lmZi5tcCBoDQogICAgICBoYXZlIGh4eSA6IHgg4omgIHkgOj0NCiAgICAgICAgZnVuIGhlID0+IEJvb2wuZXFfZmFsc2VfaWZmLm1wIGhzLjEgKGJlcV9pZmZfZXEubXByIGhlKQ0KICAgICAgZXhhY3QgTGlzdC5ub3RfbWVtX2NvbnNfb2ZfbmVfb2Zfbm90X21lbSBoeHkgKGloIGhzLjIpDQoNCi8tLSBBIHZhcmlhYmxlIGJvdW5kIGJ5IHRoZSBvdXRlciBxdWFudGlmaWVyIGlzIG5vdCBmcmVlIGluIHRoYXQgZm9ybXVsYS4gLS8NCnRoZW9yZW0gbm90X2ZyZWVfYWxsX3NlbGYgKHggOiBOYXQpIChhIDogRm9ybXVsYSkgOg0KICAgIHgg4oiJIGZyZWVWYXJzICguYWxsIHggYSkgOj0gYnkNCiAgaW50cm8gaA0KICBoYXZlIGhuIDogeCDiiaAgeCA6PSBibmVfaWZmX25lLm1wIChMaXN0Lm1lbV9maWx0ZXIubXAgaCkuMg0KICBleGFjdCBobiByZmwNCg0KcHJpdmF0ZSB0aGVvcmVtIG5vdF9mcmVlX2FsbF9vZl9ub3RfZnJlZSAoaSB4IDogTmF0KSAoYSA6IEZvcm11bGEpDQogICAgKGggOiB4IOKIiSBmcmVlVmFycyBhKSA6IHgg4oiJIGZyZWVWYXJzICguYWxsIGkgYSkgOj0NCiAgZnVuIGh4ID0+IGggKExpc3QubWVtX2ZpbHRlci5tcCBoeCkuMQ0KDQovLS0gRXZlcnkgc3VjY2Vzc2Z1bCByZW5hbWluZyB0byBhIGRpc3RpbmN0IG5hbWUgcmVtb3ZlcyB0aGUgb2xkIGZyZWUgbmFtZS4gLS8NCnRoZW9yZW0gbm90X2ZyZWVfb2Zfc3Vic3RfdmFyIChhIGIgOiBGb3JtdWxhKSAoeCB5IDogTmF0KSAoaG5lIDogeCDiiaAgeSkNCiAgICAoc3VjY2VzcyA6IHN1YnN0PyBhIHggKC52YXIgeSkgPSBzb21lIGIpIDogeCDiiIkgZnJlZVZhcnMgYiA6PSBieQ0KICBpbmR1Y3Rpb24gYSBnZW5lcmFsaXppbmcgYiB3aXRoDQogIHwgZmFsc3VtID0+DQogICAgICBoYXZlIGhiIDogRm9ybXVsYS5mYWxzdW0gPSBiIDo9IE9wdGlvbi5zb21lLmluaiBzdWNjZXNzDQogICAgICBzdWJzdCBiDQogICAgICBleGFjdCBMaXN0Lm5vdF9tZW1fbmlsDQogIHwgZXEgdCB1ID0+DQogICAgICBoYXZlIGhiIDogRm9ybXVsYS5lcSAoc3Vic3RUZXJtIHQgeCAoLnZhciB5KSkgKHN1YnN0VGVybSB1IHggKC52YXIgeSkpID0gYiA6PQ0KICAgICAgICBPcHRpb24uc29tZS5pbmogc3VjY2Vzcw0KICAgICAgc3Vic3QgYg0KICAgICAgZXhhY3QgTGlzdC5ub3RfbWVtX2FwcGVuZA0KICAgICAgICAobm90X21lbV9zdWJzdFRlcm1fdmFyIHQgeCB5IGhuZSkgKG5vdF9tZW1fc3Vic3RUZXJtX3ZhciB1IHggeSBobmUpDQogIHwgbHQgdCB1ID0+DQogICAgICBoYXZlIGhiIDogRm9ybXVsYS5sdCAoc3Vic3RUZXJtIHQgeCAoLnZhciB5KSkgKHN1YnN0VGVybSB1IHggKC52YXIgeSkpID0gYiA6PQ0KICAgICAgICBPcHRpb24uc29tZS5pbmogc3VjY2Vzcw0KICAgICAgc3Vic3QgYg0KICAgICAgZXhhY3QgTGlzdC5ub3RfbWVtX2FwcGVuZA0KICAgICAgICAobm90X21lbV9zdWJzdFRlcm1fdmFyIHQgeCB5IGhuZSkgKG5vdF9tZW1fc3Vic3RUZXJtX3ZhciB1IHggeSBobmUpDQogIHwgaW1wIGEgYyBpaGEgaWhjID0+DQogICAgICBjYXNlcyBoYSA6IHN1YnN0PyBhIHggKC52YXIgeSkgd2l0aA0KICAgICAgfCBub25lID0+DQogICAgICAgICAgc2ltcCBvbmx5IFtzdWJzdD8sIGhhXSBhdCBzdWNjZXNzDQogICAgICAgICAgY2FzZXMgc3VjY2Vzcw0KICAgICAgfCBzb21lIGEnID0+DQogICAgICAgICAgY2FzZXMgaGMgOiBzdWJzdD8gYyB4ICgudmFyIHkpIHdpdGgNCiAgICAgICAgICB8IG5vbmUgPT4NCiAgICAgICAgICAgICAgc2ltcCBvbmx5IFtzdWJzdD8sIGhhLCBoY10gYXQgc3VjY2Vzcw0KICAgICAgICAgICAgICBjYXNlcyBzdWNjZXNzDQogICAgICAgICAgfCBzb21lIGMnID0+DQogICAgICAgICAgICAgIHNpbXAgb25seSBbc3Vic3Q/LCBoYSwgaGNdIGF0IHN1Y2Nlc3MNCiAgICAgICAgICAgICAgaGF2ZSBoYiA6IEZvcm11bGEuaW1wIGEnIGMnID0gYiA6PSBPcHRpb24uc29tZS5pbmogc3VjY2Vzcw0KICAgICAgICAgICAgICBzdWJzdCBiDQogICAgICAgICAgICAgIGV4YWN0IExpc3Qubm90X21lbV9hcHBlbmQgKGloYSBhJyBoYSkgKGloYyBjJyBoYykNCiAgfCBhbGwgaSBhIGloID0+DQogICAgICBzaW1wIG9ubHkgW3N1YnN0P10gYXQgc3VjY2Vzcw0KICAgICAgc3BsaXQgYXQgc3VjY2Vzcw0KICAgICAgbmV4dCBocyA9Pg0KICAgICAgICBoYXZlIGhiIDogRm9ybXVsYS5hbGwgaSBhID0gYiA6PSBPcHRpb24uc29tZS5pbmogc3VjY2Vzcw0KICAgICAgICBzdWJzdCBiDQogICAgICAgIHJjYXNlcyBCb29sLm9yX2VxX3RydWVfaWZmLm1wIGhzIHdpdGggaGl4IHwgaG5vDQogICAgICAgIMK3IGhhdmUgaGkgOiBpID0geCA6PSBlcV9vZl9iZXEgaGl4DQogICAgICAgICAgc3Vic3QgaQ0KICAgICAgICAgIGV4YWN0IG5vdF9mcmVlX2FsbF9zZWxmIHggYQ0KICAgICAgICDCtyBoYXZlIGhuIDogaGFzTmF0IHggKGZyZWVWYXJzIGEpID0gZmFsc2UgOj0gYnkNCiAgICAgICAgICAgIHNpbXBhIG9ubHkgW0Jvb2wubm90X2VxX3RydWUnXSB1c2luZyBobm8NCiAgICAgICAgICBleGFjdCBub3RfZnJlZV9hbGxfb2Zfbm90X2ZyZWUgaSB4IGENCiAgICAgICAgICAgIChub3RfbWVtX29mX2hhc05hdF9mYWxzZSB4IChmcmVlVmFycyBhKSBobikNCiAgICAgIG5leHQgXyA9Pg0KICAgICAgICBzcGxpdCBhdCBzdWNjZXNzDQogICAgICAgIG5leHQgXyA9PiBjYXNlcyBzdWNjZXNzDQogICAgICAgIG5leHQgXyA9Pg0KICAgICAgICAgIGNhc2VzIGhhIDogc3Vic3Q/IGEgeCAoLnZhciB5KSB3aXRoDQogICAgICAgICAgfCBub25lID0+DQogICAgICAgICAgICAgIHNpbXAgb25seSBbaGFdIGF0IHN1Y2Nlc3MNCiAgICAgICAgICAgICAgY2FzZXMgc3VjY2Vzcw0KICAgICAgICAgIHwgc29tZSBhJyA9Pg0KICAgICAgICAgICAgICBzaW1wIG9ubHkgW2hhXSBhdCBzdWNjZXNzDQogICAgICAgICAgICAgIGhhdmUgaGIgOiBGb3JtdWxhLmFsbCBpIGEnID0gYiA6PSBPcHRpb24uc29tZS5pbmogc3VjY2Vzcw0KICAgICAgICAgICAgICBzdWJzdCBiDQogICAgICAgICAgICAgIGV4YWN0IG5vdF9mcmVlX2FsbF9vZl9ub3RfZnJlZSBpIHggYScgKGloIGEnIGhhKQ0KDQovLS0gRnJlc2ggdmFyaWFibGUgc3Vic3RpdHV0aW9uIHN1cHBsaWVzIGJvdGggaXRzIHJlc3VsdCBhbmQgdGhlIEZSRVNIIHByb3BlcnR5LiAtLw0KdGhlb3JlbSBleGlzdHNfc3Vic3RfdmFyX2ZyZXNoIChhIDogRm9ybXVsYSkgKHggeSA6IE5hdCkgKGhuZSA6IHgg4omgIHkpDQogICAgKGZyZXNoIDogeSDiiIkgZm9ybXVsYU5hbWVzIGEpIDoNCiAgICDiiIMgYiA6IEZvcm11bGEsIHN1YnN0PyBhIHggKC52YXIgeSkgPSBzb21lIGIg4oinIHgg4oiJIGZyZWVWYXJzIGIgOj0gYnkNCiAgb2J0YWluIOKfqGIsIHN1Y2Nlc3Pin6kgOj0gZXhpc3RzX3N1YnN0X3Zhcl9vZl9mcmVzaCBhIHggeSBmcmVzaA0KICBleGFjdCDin6hiLCBzdWNjZXNzLCBub3RfZnJlZV9vZl9zdWJzdF92YXIgYSBiIHggeSBobmUgc3VjY2Vzc+KfqQ0KDQplbmQgRUZBMS5TeW50YXgNCg==', 'FormulaRenamingFreshnessAudit.lean': 'bW9kdWxlDQpwdWJsaWMgaW1wb3J0IENoYW1waW9uLkVGQTMwMy5Qcm9vZi5Gb3JtdWxhUmVuYW1pbmdGcmVzaG5lc3MNCg0KI3ByaW50IGF4aW9tcyBFRkExLlN5bnRheC5ub3RfZnJlZV9hbGxfc2VsZg0KI3ByaW50IGF4aW9tcyBFRkExLlN5bnRheC5ub3RfZnJlZV9vZl9zdWJzdF92YXINCiNwcmludCBheGlvbXMgRUZBMS5TeW50YXguZXhpc3RzX3N1YnN0X3Zhcl9mcmVzaA0K'}
HASHES={'Champion/K214/Source/Head5Equality.lean': '1e8f1bbf5a71bb7e21a79c6ea9c5ae077ad7c6e634a426476a138261aa566e84', 'Champion/K214/Source/Head5EqualityAudit.lean': '342ba9173c769fffd2915433078bba99a78dfbdc7d77cf9598c60ee623d1efda', 'Champion/EFA303/Proof/FormulaRenamingFreshness.lean': '21286a08875cdd1ec34033172f1cfbaf9792a8c1b669fb7f6e4f029ca5686460', 'FormulaRenamingFreshnessAudit.lean': 'e8c7c16b86372880781a756ffe7d603de7322c96c2d9902a283da92d9566d5e4'}

import base64
OUT=Path('C:/K215Proof/Champions20261113/next-lemmas47');OUT.mkdir(parents=True,exist_ok=True)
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
 ('Champion/K214/Source/Program',Path('C:/K215Proof/Champions20261113/next-lemmas44'),'260290b7d67b98b8cf738c3a935c78af1c973d841e74ef56510f619ce63f4643'),
 ('Champion/K214/Source/Head5Prefix',Path('C:/K215Proof/Champions20261113/next-lemmas44'),'b02e1c90597ee039072341f0f1e175f325ba12838e2875edb007e77859065150'),
 ('Champion/EFA303/Proof/FreshFormulaSubstitution',Path('C:/K215Proof/Champions20261113/next-lemmas44'),'8b2f90dde873ee40ddf83a245cc2c585f36e31d4e0be793952c961e51de857b9'),
 ('Champion/EFA303/Proof/FreshTermRenaming',Path('C:/K215Proof/Champions20261113/next-lemmas41'),'59f70d8269ddf8d045f1a08353a7b1ba78d0a8c94b89de387d7210c6d8f11227'),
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
