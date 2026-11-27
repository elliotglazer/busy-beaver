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

DATA={'Champion/EFA303/Proof/BooleanCases.lean': 'bW9kdWxlCnB1YmxpYyBpbXBvcnQgQ2hhbXBpb24uRUZBMzAzLlByb29mLkFyaXRobWV0aWNCYXNlCnB1YmxpYyBpbXBvcnQgQ2hhbXBpb24uRUZBMzAzLlByb29mLlN1bUNvbmdydWVuY2UKCi8tIQpUaGUgc291cmNlIHplcm8vc3VjY2Vzc29yIGNhc2UgcnVsZSBhbmQgdGhlIEJvb2xlYW4gaWRlbnRpdHkgTiBjdWJlZCA9IE4uClRoZSBjYXNlIHJ1bGUgaXMgZGVyaXZlZCBmcm9tIHJldGFpbmVkIHJvdzE5IHdpdGggYW4gZXhwbGljaXQgd2l0bmVzcyB0aGF0CmZvcmdldHMgaXRzIHByZXZpb3VzLXZhbHVlIGNvb3JkaW5hdGUuIEl0cyBwcmVtaXNlcyBhcmUgYWN0dWFsIGVxdWFsaXR5CnByb29mIG9iamVjdHMuIE5vIGluZHVjdGlvbiBvciBzZW1hbnRpYyBjYXNlIHByaW5jaXBsZSBpcyBhc3N1bWVkLgpTb3VyY2U6IHN1bV9ib29sZWFuLnB5OjIxLTI5IGFuZCBzdW1faW5kdWN0aW9uLnB5OjYzLTY1LgotLwoKQFtleHBvc2VdIHB1YmxpYyBzZWN0aW9uCm5hbWVzcGFjZSBFRkEzMDMuUHJvb2YuQm9vbGVhbkNhc2VzCm9wZW4gQ2FsY3VsdXMKb3BlbiBIb3JuRXJhc3VyZSAoQmFyZSkKb3BlbiBCYXJlSWRlbnRpdHkKb3BlbiBJZGVudGl0eUFkYXB0ZXJzCm9wZW4gQ2FydGVzaWFuCm9wZW4gQXJpdGhtZXRpY0Jhc2UKb3BlbiBTdW1Db25ncnVlbmNlIChmcmFtZSBlcmFzZSkKCi8tLSBUaGUgc291cmNlJ3MgemVybyBzZWN0aW9uLCB1c2luZyB0aGUgY29tcG9zaXRlIGlkZW50aXR5LiAtLwpkZWYgYmFzZVBhaXIgOiBOYXQgOj0gcGFpckNvZGUgMCAocGFpckNvZGUgNSA5KQoKLy0tIFRoZSBzb3VyY2UncyBzdWNjZXNzb3Igc2VjdGlvbiBULiAtLwpkZWYgc3VjY2Vzc29yUGFpciA6IE5hdCA6PSBwYWlyQ29kZSAoY29tcCAxIDUpIDkKCi8tLSBFcmFzaW5nIGEgcm93MTkgZnJhbWUgbGVhdmVzIHRoZSBvcmlnaW5hbCBhcmd1bWVudCB1bmNoYW5nZWQuIC0vCmRlZiBlcmFzZUZyYW1lIChoIDogTmF0KSA6CiAgICBCYXJlIChlcUNvZGUgKGNvbXAgZXJhc2UgKGZyYW1lIGgpKSAocGFpckNvZGUgNSA5KSkgOj0KICBsZXQgbGFzdCA6IEJhcmUgKGVxQ29kZSAoY29tcCAoY29tcCA5IDkpIChmcmFtZSBoKSkgOSkgOj0KICAgIHRyYW5zICh0cmFucyAoY29tcEFzc29jIDkgOSAoZnJhbWUgaCkpCiAgICAgIChjb21wUmlnaHQgOSAocmlnaHRQcm9qZWN0aW9uIDUgKHBhaXJDb2RlIGggOSkpKSkKICAgICAgKHJpZ2h0UHJvamVjdGlvbiBoIDkpCiAgdHJhbnMgKGNvbXBQYWlyIDUgKGNvbXAgOSA5KSAoZnJhbWUgaCkpCiAgICAocGFpckNvbmcgKGxlZnRQcm9qZWN0aW9uIDUgKHBhaXJDb2RlIGggOSkpIGxhc3QpCgovLS0gVGhlIHNvdXJjZSB3aXRuZXNzIGV2YWx1YXRlcyB0aGUgc3VjY2Vzc29yIGNhc2UgYW5kIGlnbm9yZXMgdGhlIG9sZCB2YWx1ZS4gLS8KZGVmIGNhc2VXaXRuZXNzIChmIDogTmF0KSA6IE5hdCA6PSBjb21wIChjb21wIGYgc3VjY2Vzc29yUGFpcikgZXJhc2UKCi8tLSBUaGUgd2l0bmVzcyBnaXZlcyB0aGUgc2FtZSBzdWNjZXNzb3IgY2FzZSBmb3IgZXZlcnkgcHJldmlvdXMtdmFsdWUgdGVybS4gLS8KZGVmIGNhc2VXaXRuZXNzRnJhbWUgKGYgaCA6IE5hdCkgOgogICAgQmFyZSAoZXFDb2RlIChjb21wIChjYXNlV2l0bmVzcyBmKSAoZnJhbWUgaCkpIChjb21wIGYgc3VjY2Vzc29yUGFpcikpIDo9CiAgdHJhbnMKICAgICh0cmFucyAoY29tcEFzc29jIChjb21wIGYgc3VjY2Vzc29yUGFpcikgZXJhc2UgKGZyYW1lIGgpKQogICAgICAoY29tcFJpZ2h0IChjb21wIGYgc3VjY2Vzc29yUGFpcikgKGVyYXNlRnJhbWUgaCkpKQogICAgKHJvdzEgKGNvbXAgZiBzdWNjZXNzb3JQYWlyKSkKCi8tLSBFeGFjdCBzb3VyY2UgY2FzZSBydWxlLCBjb25zdHJ1Y3RlZCBieSBhcHBseWluZyByb3cxOSB0byB0aHJlZSBwcm9vZnMuIC0vCmRlZiBjYXNlU3BsaXQgKGYgZyA6IE5hdCkKICAgIChiYXNlIDogQmFyZSAoZXFDb2RlIChjb21wIGYgYmFzZVBhaXIpIChjb21wIGcgYmFzZVBhaXIpKSkKICAgIChzdGVwIDogQmFyZSAoZXFDb2RlIChjb21wIGYgc3VjY2Vzc29yUGFpcikgKGNvbXAgZyBzdWNjZXNzb3JQYWlyKSkpIDoKICAgIEJhcmUgKGVxQ29kZSBmIGcpIDo9CiAgcm93MTkgZiBnIChjYXNlV2l0bmVzcyBmKSBiYXNlCiAgICAoc3ltbSAoY2FzZVdpdG5lc3NGcmFtZSBmIGYpKQogICAgKHRyYW5zIChjYXNlV2l0bmVzc0ZyYW1lIGYgZykgc3RlcCkKCi8tLSBMaWZ0aW5nIGEgdW5hcnkgZnVuY3Rpb24gdG8gdGhlIGZpcnN0IGNvb3JkaW5hdGUgcHJlc2VydmVzIGl0cyB6ZXJvIGNhc2UuIC0vCmRlZiB1bmFyeUJhc2UgKGYgOiBOYXQpIDoKICAgIEJhcmUgKGVxQ29kZSAoY29tcCAoY29tcCBmIDUpIGJhc2VQYWlyKSAoY29tcCBmIDApKSA6PQogIHRyYW5zIChjb21wQXNzb2MgZiA1IGJhc2VQYWlyKSAoY29tcFJpZ2h0IGYgKGxlZnRQcm9qZWN0aW9uIDAgKHBhaXJDb2RlIDUgOSkpKQoKLy0tIExpZnRpbmcgYSB1bmFyeSBmdW5jdGlvbiB0byB0aGUgZmlyc3QgY29vcmRpbmF0ZSBwcmVzZXJ2ZXMgaXRzIHN1Y2Nlc3NvciBjYXNlLiAtLwpkZWYgdW5hcnlTdGVwIChmIDogTmF0KSA6CiAgICBCYXJlIChlcUNvZGUgKGNvbXAgKGNvbXAgZiA1KSBzdWNjZXNzb3JQYWlyKSAoY29tcCAoY29tcCBmIDEpIDUpKSA6PQogIHRyYW5zCiAgICAodHJhbnMgKGNvbXBBc3NvYyBmIDUgc3VjY2Vzc29yUGFpcikgKGNvbXBSaWdodCBmIChsZWZ0UHJvamVjdGlvbiAoY29tcCAxIDUpIDkpKSkKICAgIChzeW1tIChjb21wQXNzb2MgZiAxIDUpKQoKLy0tIFN1YnN0aXR1dGUgdGhlIGlkZW50aXR5IGludG8gYSBsaWZ0ZWQgdW5hcnkgZnVuY3Rpb24uIC0vCmRlZiB1bmFyeVJlY292ZXIgKGYgOiBOYXQpIDoKICAgIEJhcmUgKGVxQ29kZSAoY29tcCAoY29tcCBmIDUpIChwYWlyQ29kZSAocGFpckNvZGUgNSA5KSAwKSkgZikgOj0KICB0cmFucwogICAgKHRyYW5zIChjb21wQXNzb2MgZiA1IChwYWlyQ29kZSAocGFpckNvZGUgNSA5KSAwKSkKICAgICAgKGNvbXBSaWdodCBmIChsZWZ0UHJvamVjdGlvbiAocGFpckNvZGUgNSA5KSAwKSkpCiAgICAocm93MSBmKQoKLy0tIFVuYXJ5IHplcm8vc3VjY2Vzc29yIGNhc2VzLCBkZXJpdmVkIGJ5IHRoZSBzb3VyY2UncyBmaXJzdC1jb29yZGluYXRlIGxpZnQuIC0vCmRlZiB1bmFyeUNhc2VTcGxpdCAoZiBnIDogTmF0KQogICAgKGJhc2UgOiBCYXJlIChlcUNvZGUgKGNvbXAgZiAwKSAoY29tcCBnIDApKSkKICAgIChzdGVwIDogQmFyZSAoZXFDb2RlIChjb21wIGYgMSkgKGNvbXAgZyAxKSkpIDogQmFyZSAoZXFDb2RlIGYgZykgOj0KICBsZXQgbGlmdGVkQmFzZSA6IEJhcmUgKGVxQ29kZSAoY29tcCAoY29tcCBmIDUpIGJhc2VQYWlyKQogICAgICAoY29tcCAoY29tcCBnIDUpIGJhc2VQYWlyKSkgOj0KICAgIHRyYW5zICh1bmFyeUJhc2UgZikgKHRyYW5zIGJhc2UgKHN5bW0gKHVuYXJ5QmFzZSBnKSkpCiAgbGV0IGxpZnRlZFN0ZXAgOiBCYXJlIChlcUNvZGUgKGNvbXAgKGNvbXAgZiA1KSBzdWNjZXNzb3JQYWlyKQogICAgICAoY29tcCAoY29tcCBnIDUpIHN1Y2Nlc3NvclBhaXIpKSA6PQogICAgdHJhbnMgKHVuYXJ5U3RlcCBmKSAodHJhbnMgKGNvbXBMZWZ0IHN0ZXAgNSkgKHN5bW0gKHVuYXJ5U3RlcCBnKSkpCiAgbGV0IGxpZnRlZCA6IEJhcmUgKGVxQ29kZSAoY29tcCBmIDUpIChjb21wIGcgNSkpIDo9CiAgICBjYXNlU3BsaXQgKGNvbXAgZiA1KSAoY29tcCBnIDUpIGxpZnRlZEJhc2UgbGlmdGVkU3RlcAogIHRyYW5zIChzeW1tICh1bmFyeVJlY292ZXIgZikpCiAgICAodHJhbnMgKGNvbXBMZWZ0IGxpZnRlZCAocGFpckNvZGUgKHBhaXJDb2RlIDUgOSkgMCkpICh1bmFyeVJlY292ZXIgZykpCgovLS0gTiBzZW5kcyB0aGUgY29uc3RhbnQgb25lIHRvIHplcm8sIGFzIGEgc3Vic3RpdHV0aW9uIGludG8gaXRzIHN1Y2Nlc3NvciBsYXcuIC0vCmRlZiB6ZXJvVGVzdE9uZSA6IEJhcmUgKGVxQ29kZSAoY29tcCB6ZXJvVGVzdCBvbmUpIDApIDo9CiAgdHJhbnMgKHN5bW0gKGNvbXBBc3NvYyB6ZXJvVGVzdCAxIDApKQogICAgKHRyYW5zIChjb21wTGVmdCB6ZXJvVGVzdFN1Y2Nlc3NvciAwKSAoemVyb0NvbXAgMCkpCgovLS0gVGhlIHNvdXJjZSBCb29sZWFuIHN0YWJpbGl0eSBpZGVudGl0eSBOIGN1YmVkID0gTi4gLS8KZGVmIHplcm9UZXN0VHJpcGxlIDoKICAgIEJhcmUgKGVxQ29kZSAoY29tcCB6ZXJvVGVzdCAoY29tcCB6ZXJvVGVzdCB6ZXJvVGVzdCkpIHplcm9UZXN0KSA6PQogIGxldCBkb3VibGVaZXJvIDogQmFyZSAoZXFDb2RlIChjb21wIChjb21wIHplcm9UZXN0IHplcm9UZXN0KSAwKSAwKSA6PQogICAgdHJhbnMgKGNvbXBBc3NvYyB6ZXJvVGVzdCB6ZXJvVGVzdCAwKQogICAgICAodHJhbnMgKGNvbXBSaWdodCB6ZXJvVGVzdCB6ZXJvVGVzdFplcm8pIHplcm9UZXN0T25lKQogIGxldCB0cmlwbGVaZXJvIDogQmFyZQogICAgICAoZXFDb2RlIChjb21wIChjb21wIHplcm9UZXN0IChjb21wIHplcm9UZXN0IHplcm9UZXN0KSkgMCkgb25lKSA6PQogICAgdHJhbnMgKGNvbXBBc3NvYyB6ZXJvVGVzdCAoY29tcCB6ZXJvVGVzdCB6ZXJvVGVzdCkgMCkKICAgICAgKHRyYW5zIChjb21wUmlnaHQgemVyb1Rlc3QgZG91YmxlWmVybykgemVyb1Rlc3RaZXJvKQogIGxldCBkb3VibGVTdGVwIDogQmFyZSAoZXFDb2RlIChjb21wIChjb21wIHplcm9UZXN0IHplcm9UZXN0KSAxKSBvbmUpIDo9CiAgICB0cmFucyAoY29tcEFzc29jIHplcm9UZXN0IHplcm9UZXN0IDEpCiAgICAgICh0cmFucyAoY29tcFJpZ2h0IHplcm9UZXN0IHplcm9UZXN0U3VjY2Vzc29yKSB6ZXJvVGVzdFplcm8pCiAgbGV0IHRyaXBsZVN0ZXAgOiBCYXJlCiAgICAgIChlcUNvZGUgKGNvbXAgKGNvbXAgemVyb1Rlc3QgKGNvbXAgemVyb1Rlc3QgemVyb1Rlc3QpKSAxKSAwKSA6PQogICAgdHJhbnMgKGNvbXBBc3NvYyB6ZXJvVGVzdCAoY29tcCB6ZXJvVGVzdCB6ZXJvVGVzdCkgMSkKICAgICAgKHRyYW5zIChjb21wUmlnaHQgemVyb1Rlc3QgZG91YmxlU3RlcCkgemVyb1Rlc3RPbmUpCiAgdW5hcnlDYXNlU3BsaXQgKGNvbXAgemVyb1Rlc3QgKGNvbXAgemVyb1Rlc3QgemVyb1Rlc3QpKSB6ZXJvVGVzdAogICAgKHRyYW5zIHRyaXBsZVplcm8gKHN5bW0gemVyb1Rlc3RaZXJvKSkKICAgICh0cmFucyB0cmlwbGVTdGVwIChzeW1tIHplcm9UZXN0U3VjY2Vzc29yKSkKCmVuZCBFRkEzMDMuUHJvb2YuQm9vbGVhbkNhc2VzCg==', 'Champion/PRA243/Proof/ReadingSubstitution.lean': 'bW9kdWxlDQoNCnB1YmxpYyBpbXBvcnQgQ2hhbXBpb24uUFJBMjQzLlByb29mLkNvbnRleHRFeHBhbnNpb24NCg0KLy0hDQpUZXJtIHN1YnN0aXR1dGlvbiBpbiBmaW5pdGUgcXVhbnRpZmllci1mcmVlIHJlYWRpbmdzLiBQdWxsaW5nIHZhbHVhdGlvbnMgYmFjaw0KYWxvbmcgdGhlIGV4YWN0IHRlcm0gbWFwIHByZXNlcnZlcyB2YWxpZGl0eSBldmVuIHdoZW4gZGlzdGluY3QgYXRvbXMgY29sbGFwc2UuDQpUaGUgZmluYWwgbGVtbWEgYXBwbGllcyB0aGlzIG9wZXJhdGlvbiB0byB0aGUgZW50aXJlIGV4dHJhY3RlZCBmaW5pdGUgY29udGV4dC4NCi0vDQoNCkBbZXhwb3NlXSBwdWJsaWMgc2VjdGlvbg0KDQpuYW1lc3BhY2UgUFJBMjQzLkhlcmJyYW5kDQoNCm9wZW4gRkZMLkZpcnN0T3JkZXINCg0KdmFyaWFibGUge0wgOiBMYW5ndWFnZX0NCg0KLy0tIFB1bGwgYSBCb29sZWFuIGF0b20gdmFsdWF0aW9uIGJhY2sgYWxvbmcgdGhlIHNwZWNpZmllZCB0ZXJtIHJld3JpdGluZy4gLS8NCmRlZiBBdG9tVmFsdWF0aW9uLnB1bGxiYWNrIChyaG8gOiBSZXcgTCBOYXQgMCBOYXQgMCkgKHYgOiBBdG9tVmFsdWF0aW9uIEwpIDoNCiAgICBBdG9tVmFsdWF0aW9uIEwgOj0NCiAgZnVuIGsgciB0cyA9PiB2IGsgciAoZnVuIGkgPT4gcmhvICh0cyBpKSkNCg0KbmFtZXNwYWNlIFFmRm9ybXVsYQ0KDQovLS0gUmV3cml0ZSB0aGUgYWN0dWFsIHRlcm1zIGF0IGV2ZXJ5IGF0b20gd2hpbGUgcHJlc2VydmluZyB0aGUgQm9vbGVhbiBzeW50YXguIC0vDQpkZWYgcmV3IChyaG8gOiBSZXcgTCBOYXQgMCBOYXQgMCkgOiBRZkZvcm11bGEgTCDihpIgUWZGb3JtdWxhIEwNCiAgfCAudmVydW0gPT4gLnZlcnVtDQogIHwgLmZhbHN1bSA9PiAuZmFsc3VtDQogIHwgLnJlbCByIHRzID0+IC5yZWwgciAoZnVuIGkgPT4gcmhvICh0cyBpKSkNCiAgfCAubnJlbCByIHRzID0+IC5ucmVsIHIgKGZ1biBpID0+IHJobyAodHMgaSkpDQogIHwgLmFuZCBBIEIgPT4gLmFuZCAocmV3IHJobyBBKSAocmV3IHJobyBCKQ0KICB8IC5vciBBIEIgPT4gLm9yIChyZXcgcmhvIEEpIChyZXcgcmhvIEIpDQoNCi8tLSBUaGUgZmluaXRlIHJlYWRpbmcgbWFwIGlzIGV4YWN0bHkgdGhlIG9yaWdpbmFsIEZvdW5kYXRpb24gZm9ybXVsYSByZXdyaXRpbmcuIC0vDQp0aGVvcmVtIHJld190b0Zvcm11bGEgKHJobyA6IFJldyBMIE5hdCAwIE5hdCAwKSAoQSA6IFFmRm9ybXVsYSBMKSA6DQogICAgKHJldyByaG8gQSkudG9Gb3JtdWxhID0gU2VtaWZvcm11bGEucmV3QXV4IHJobyBBLnRvRm9ybXVsYSA6PSBieQ0KICBpbmR1Y3Rpb24gQSB3aXRoDQogIHwgdmVydW0gPT4gcmZsDQogIHwgZmFsc3VtID0+IHJmbA0KICB8IHJlbCByIHRzID0+IHJmbA0KICB8IG5yZWwgciB0cyA9PiByZmwNCiAgfCBhbmQgQSBCIGloQSBpaEIgPT4gZXhhY3QgY29uZ3IgKGNvbmdyQXJnIFNlbWlmb3JtdWxhLmFuZCBpaEEpIGloQg0KICB8IG9yIEEgQiBpaEEgaWhCID0+IGV4YWN0IGNvbmdyIChjb25nckFyZyBTZW1pZm9ybXVsYS5vciBpaEEpIGloQg0KDQovLS0gUmV3cml0aW5nIGEgcmVhZGluZyBpcyBldmFsdWF0ZWQgYnkgcHVsbGluZyBiYWNrIHRoZSB0YXJnZXQgYXRvbSB2YWx1YXRpb24uIC0vDQp0aGVvcmVtIHJld19ob2xkcyAocmhvIDogUmV3IEwgTmF0IDAgTmF0IDApIChBIDogUWZGb3JtdWxhIEwpICh2IDogQXRvbVZhbHVhdGlvbiBMKSA6DQogICAgKHJldyByaG8gQSkuaG9sZHMgdiDihpQgQS5ob2xkcyAoQXRvbVZhbHVhdGlvbi5wdWxsYmFjayByaG8gdikgOj0gYnkNCiAgaW5kdWN0aW9uIEEgd2l0aA0KICB8IHZlcnVtID0+IHJmbA0KICB8IGZhbHN1bSA9PiByZmwNCiAgfCByZWwgciB0cyA9PiByZmwNCiAgfCBucmVsIHIgdHMgPT4gcmZsDQogIHwgYW5kIEEgQiBpaEEgaWhCID0+IGV4YWN0IGFuZF9jb25nciBpaEEgaWhCDQogIHwgb3IgQSBCIGloQSBpaEIgPT4gZXhhY3Qgb3JfY29uZ3IgaWhBIGloQg0KDQovLS0gVmFsaWRpdHkgc3Vydml2ZXMgYW55IHRlcm0gcmV3cml0aW5nLCB3aXRob3V0IGFuIGluamVjdGl2aXR5IGFzc3VtcHRpb24uIC0vDQp0aGVvcmVtIHJld192YWxpZCAocmhvIDogUmV3IEwgTmF0IDAgTmF0IDApIChBIDogUWZGb3JtdWxhIEwpDQogICAgKGggOiDiiIAgdiA6IEF0b21WYWx1YXRpb24gTCwgQS5ob2xkcyB2KSA6DQogICAg4oiAIHYgOiBBdG9tVmFsdWF0aW9uIEwsIChyZXcgcmhvIEEpLmhvbGRzIHYgOj0gYnkNCiAgaW50cm8gdg0KICBleGFjdCAocmV3X2hvbGRzIHJobyBBIHYpLm1wciAoaCAoQXRvbVZhbHVhdGlvbi5wdWxsYmFjayByaG8gdikpDQoNCmVuZCBRZkZvcm11bGENCg0KbmFtZXNwYWNlIENvbnRleHRFeHBhbnNpb24NCg0KLy0tIFJlYWQgdGhlIGZpbml0ZSBjb250ZXh0IGFzIG9uZSBkaXNqdW5jdGlvbiwgd2l0aCB0aGUgZW1wdHkgY29udGV4dCBmYWxzZS4gLS8NCmRlZiByZWFkaW5nIHt4cyA6IExpc3QgKFByb3Bvc2l0aW9uIEwpfSAoZSA6IENvbnRleHRFeHBhbnNpb24gTCB4cykgOiBRZkZvcm11bGEgTCA6PQ0KICBtYXRjaCBlIHdpdGgNCiAgfCAubmlsID0+IC5mYWxzdW0NCiAgfCAuY29ucyBoZWFkIHRhaWwgPT4gLm9yIGhlYWQucmVhZGluZyAocmVhZGluZyB0YWlsKQ0KDQovLS0gQ29tYmluaW5nIGEgY29udGV4dCdzIHJlYWRpbmdzIGxlYXZlcyBpdHMgdmFsdWF0aW9uIHNlbWFudGljcyB1bmNoYW5nZWQuIC0vDQp0aGVvcmVtIHJlYWRpbmdfaG9sZHMge3hzIDogTGlzdCAoUHJvcG9zaXRpb24gTCl9IChlIDogQ29udGV4dEV4cGFuc2lvbiBMIHhzKQ0KICAgICh2IDogQXRvbVZhbHVhdGlvbiBMKSA6IGUucmVhZGluZy5ob2xkcyB2IOKGlCBlLmhvbGRzIHYgOj0gYnkNCiAgaW5kdWN0aW9uIGUgd2l0aA0KICB8IG5pbCA9PiByZmwNCiAgfCBjb25zIGhlYWQgdGFpbCBpaCA9PiBleGFjdCBvcl9jb25nciBJZmYucmZsIGloDQoNCi8tLSBFdmVyeSB2YWxpZCBleHRyYWN0ZWQgY29udGV4dCByZXRhaW5zIHZhbGlkaXR5IGFmdGVyIHRoZSBzcGVjaWZpZWQgdGVybSBzdWJzdGl0dXRpb24uIC0vDQp0aGVvcmVtIHJld3JpdHRlbl9yZWFkaW5nX3ZhbGlkIHt4cyA6IExpc3QgKFByb3Bvc2l0aW9uIEwpfQ0KICAgIChlIDogQ29udGV4dEV4cGFuc2lvbiBMIHhzKSAocmhvIDogUmV3IEwgTmF0IDAgTmF0IDApIChoIDogZS52YWxpZCkgOg0KICAgIOKIgCB2IDogQXRvbVZhbHVhdGlvbiBMLCAoUWZGb3JtdWxhLnJldyByaG8gZS5yZWFkaW5nKS5ob2xkcyB2IDo9IGJ5DQogIGFwcGx5IFFmRm9ybXVsYS5yZXdfdmFsaWQNCiAgaW50cm8gdg0KICBleGFjdCAocmVhZGluZ19ob2xkcyBlIHYpLm1wciAoaCB2KQ0KDQplbmQgQ29udGV4dEV4cGFuc2lvbg0KZW5kIFBSQTI0My5IZXJicmFuZA0K', 'BooleanCasesAudit.lean': 'bW9kdWxlCnB1YmxpYyBpbXBvcnQgQ2hhbXBpb24uRUZBMzAzLlByb29mLkJvb2xlYW5DYXNlcwojY2hlY2sgQEVGQTMwMy5Qcm9vZi5Cb29sZWFuQ2FzZXMuZXJhc2VGcmFtZQojcHJpbnQgYXhpb21zIEVGQTMwMy5Qcm9vZi5Cb29sZWFuQ2FzZXMuZXJhc2VGcmFtZQojY2hlY2sgQEVGQTMwMy5Qcm9vZi5Cb29sZWFuQ2FzZXMuY2FzZVdpdG5lc3NGcmFtZQojcHJpbnQgYXhpb21zIEVGQTMwMy5Qcm9vZi5Cb29sZWFuQ2FzZXMuY2FzZVdpdG5lc3NGcmFtZQojY2hlY2sgQEVGQTMwMy5Qcm9vZi5Cb29sZWFuQ2FzZXMuY2FzZVNwbGl0CiNwcmludCBheGlvbXMgRUZBMzAzLlByb29mLkJvb2xlYW5DYXNlcy5jYXNlU3BsaXQKI2NoZWNrIEBFRkEzMDMuUHJvb2YuQm9vbGVhbkNhc2VzLnVuYXJ5QmFzZQojcHJpbnQgYXhpb21zIEVGQTMwMy5Qcm9vZi5Cb29sZWFuQ2FzZXMudW5hcnlCYXNlCiNjaGVjayBARUZBMzAzLlByb29mLkJvb2xlYW5DYXNlcy51bmFyeVN0ZXAKI3ByaW50IGF4aW9tcyBFRkEzMDMuUHJvb2YuQm9vbGVhbkNhc2VzLnVuYXJ5U3RlcAojY2hlY2sgQEVGQTMwMy5Qcm9vZi5Cb29sZWFuQ2FzZXMudW5hcnlSZWNvdmVyCiNwcmludCBheGlvbXMgRUZBMzAzLlByb29mLkJvb2xlYW5DYXNlcy51bmFyeVJlY292ZXIKI2NoZWNrIEBFRkEzMDMuUHJvb2YuQm9vbGVhbkNhc2VzLnVuYXJ5Q2FzZVNwbGl0CiNwcmludCBheGlvbXMgRUZBMzAzLlByb29mLkJvb2xlYW5DYXNlcy51bmFyeUNhc2VTcGxpdAojY2hlY2sgQEVGQTMwMy5Qcm9vZi5Cb29sZWFuQ2FzZXMuemVyb1Rlc3RPbmUKI3ByaW50IGF4aW9tcyBFRkEzMDMuUHJvb2YuQm9vbGVhbkNhc2VzLnplcm9UZXN0T25lCiNjaGVjayBARUZBMzAzLlByb29mLkJvb2xlYW5DYXNlcy56ZXJvVGVzdFRyaXBsZQojcHJpbnQgYXhpb21zIEVGQTMwMy5Qcm9vZi5Cb29sZWFuQ2FzZXMuemVyb1Rlc3RUcmlwbGUK', 'ReadingSubstitutionAudit.lean': 'bW9kdWxlCnB1YmxpYyBpbXBvcnQgQ2hhbXBpb24uUFJBMjQzLlByb29mLlJlYWRpbmdTdWJzdGl0dXRpb24KI2NoZWNrIEBQUkEyNDMuSGVyYnJhbmQuUWZGb3JtdWxhLnJld190b0Zvcm11bGEKI3ByaW50IGF4aW9tcyBQUkEyNDMuSGVyYnJhbmQuUWZGb3JtdWxhLnJld190b0Zvcm11bGEKI2NoZWNrIEBQUkEyNDMuSGVyYnJhbmQuUWZGb3JtdWxhLnJld19ob2xkcwojcHJpbnQgYXhpb21zIFBSQTI0My5IZXJicmFuZC5RZkZvcm11bGEucmV3X2hvbGRzCiNjaGVjayBAUFJBMjQzLkhlcmJyYW5kLlFmRm9ybXVsYS5yZXdfdmFsaWQKI3ByaW50IGF4aW9tcyBQUkEyNDMuSGVyYnJhbmQuUWZGb3JtdWxhLnJld192YWxpZAojY2hlY2sgQFBSQTI0My5IZXJicmFuZC5Db250ZXh0RXhwYW5zaW9uLnJlYWRpbmdfaG9sZHMKI3ByaW50IGF4aW9tcyBQUkEyNDMuSGVyYnJhbmQuQ29udGV4dEV4cGFuc2lvbi5yZWFkaW5nX2hvbGRzCiNjaGVjayBAUFJBMjQzLkhlcmJyYW5kLkNvbnRleHRFeHBhbnNpb24ucmV3cml0dGVuX3JlYWRpbmdfdmFsaWQKI3ByaW50IGF4aW9tcyBQUkEyNDMuSGVyYnJhbmQuQ29udGV4dEV4cGFuc2lvbi5yZXdyaXR0ZW5fcmVhZGluZ192YWxpZAo='}
HASHES={'Champion/EFA303/Proof/BooleanCases.lean': 'f1231ad1552a7f45ec05c825b5662ea7ddc643719d963ca7594a2ab64928b541', 'Champion/PRA243/Proof/ReadingSubstitution.lean': 'aa04d493efc30f81837180fecf8e5909e7856558979d18e27548f4f520f78d40', 'BooleanCasesAudit.lean': 'f032e87c1acb66123d73c404c8441c61142ebba36eb7a7650dee0ba22e0414cf', 'ReadingSubstitutionAudit.lean': 'feb6feb24fdb785e9ed2a963820f90dcf68b05270e4c42fe7c8c59248cb6a2fe'}

import base64
OUT=Path('C:/K215Proof/Champions20261113/next-lemmas27');OUT.mkdir(parents=True,exist_ok=True)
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
