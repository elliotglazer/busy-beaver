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

DATA={'Champion/K214/Semantic/SafeSeedSemantics.lean': 'bW9kdWxlCnB1YmxpYyBpbXBvcnQgQ2hhbXBpb24uSzIxNC5TZW1hbnRpYy5TYWZlU2VlZEVudmlyb25tZW50CgovLSEKSzIxNCdzIGZ1bGwgc2FmZS1uZWdhdGl2ZSBzZWVkIHNlbWFudGljcyBmb3IgZGlzdGluY3Qgcm9sZSBsYWJlbHMuClNvdXJjZTogZ2VuZXJhbGl6ZWQtc2FmZS1zZWVkLnR4dCwgbGluZXMgMjctMTAwLiBUaGUgYXJiaXRyYXJ5IG1hdHJpeCBpcwppbmRlcGVuZGVudCBvZiB0aGUgZml4ZWQgcHJpdmF0ZSBsYWJlbCBjLiBUaGUgcmVwZWF0ZWQtcm9sZSBjYXNlIHJlbWFpbnMKc2VwYXJhdGU7IG5vIGVxdWFsaXR5LCBpcnJlZmxleGl2aXR5IG9yIG90aGVyIHNldC10aGVvcmV0aWMgYXhpb20gaXMgdXNlZC4KLS8KCkBbZXhwb3NlXSBwdWJsaWMgc2VjdGlvbgpuYW1lc3BhY2UgSzIxNC5TYWZlU2VlZAoKb3BlbiBTZXRUaGVvcnkuQnVzeUJlYXZlci5aRkMuVGFyc2tpCm9wZW4gU2V0VGhlb3J5LkJ1c3lCZWF2ZXIuWkZDLktTZWVkMjIyIChTZWVkUHJvcCkKb3BlbiBTYWZlU2VlZExvZ2ljCgp1bml2ZXJzZSB1CnZhcmlhYmxlIHtWIDogVHlwZSB1fQoKcHJpdmF0ZSB0aGVvcmVtIHVwZGF0ZV9vdmVyd3JpdGUgKGUgOiBOYXQg4oaSIFYpIChpIDogTmF0KSAoeCB5IDogVikgOgogICAgdXBkYXRlICh1cGRhdGUgZSBpIHgpIGkgeSA9IHVwZGF0ZSBlIGkgeSA6PSBieQogIGZ1bmV4dCBuCiAgYnlfY2FzZXMgaCA6IG4gPSBpIDw7PiBzaW1wIFt1cGRhdGUsIGhdCgpwcml2YXRlIHRoZW9yZW0gbm9ybWFsaXplX3JlcXVlc3QgKG1lbSA6IFYg4oaSIFYg4oaSIFByb3ApIChtIDogTkYpCiAgICAoRSA6IE5hdCDihpIgVikgKGIgYyA6IE5hdCkgKEMgOiBWKSAoQiA6IFYg4oaSIFByb3ApCiAgICAoaGNiIDogYyDiiaAgYikgKGhDIDogRSBjID0gQykKICAgIChoQiA6IOKIgCB5LCBTYXQgbWVtICh1cGRhdGUgRSBiIHkpIG0g4oaUIEIgeSkgOgogICAgU2F0IG1lbSBFIChyZXF1ZXN0Rm9ybXVsYSBiIGMgbSkg4oaUCiAgICAgIOKIgCB5LCAo4oiAIHosIG1lbSB6IEMg4oaSIEIgeikg4oaSIEIgeSA6PSBieQogIGhhdmUgaGMgKHogOiBWKSA6IHVwZGF0ZSBFIGIgeiBjID0gQyA6PSBieQogICAgcncgW3VwZGF0ZV9vdGhlciBFIHogaGNiLCBoQ10KICBzaW1wIG9ubHkgW3JlcXVlc3RGb3JtdWxhLCBTYXQsIHVwZGF0ZV9vdmVyd3JpdGUsIHVwZGF0ZV9zYW1lLCBoYywgaEJdCgp2YXJpYWJsZSAobWVtIDogViDihpIgViDihpIgUHJvcCkgKG0gOiBORikgKGMgOiBOYXQpCnZhcmlhYmxlIChobSA6IOKIgCBlMSBlMiA6IE5hdCDihpIgViwgKOKIgCBuLCBuIOKJoCBjIOKGkiBlMSBuID0gZTIgbikg4oaSCiAgKFNhdCBtZW0gZTEgbSDihpQgU2F0IG1lbSBlMiBtKSkKaW5jbHVkZSBobQoKLy0tIE5vcm1hbGl6ZSB0aGUgcmVxdWVzdCBhdCB0aGUgcm9vdCBpbnB1dCwgcHJlc2VydmluZyB0aGUgY29udGFpbmVyIEMuIC0vCnRoZW9yZW0gc2F0X3JlcXVlc3Rfcm9vdCAoZSA6IE5hdCDihpIgVikgKGEgYiA6IE5hdCkgKGhjYiA6IGMg4omgIGIpIChDIDogVikgOgogICAgU2F0IG1lbSAodXBkYXRlIGUgYyBDKSAocmVxdWVzdEZvcm11bGEgYiBjIG0pIOKGlAogICAgICBOZWdhdGl2ZVJlcXVlc3QgbWVtIChtYXRyaXggbWVtIGUgYSBiIG0pIEMgKGUgYSkgOj0gYnkKICBleGFjdCBub3JtYWxpemVfcmVxdWVzdCBtZW0gbSAodXBkYXRlIGUgYyBDKSBiIGMgQwogICAgKGZ1biB5ID0+IG1hdHJpeCBtZW0gZSBhIGIgbSAoZSBhKSB5KSBoY2IgKHVwZGF0ZV9zYW1lIGUgYyBDKQogICAgKHNhdF9tYXRyaXhfcm9vdCBtZW0gbSBjIGhtIGUgYSBiIEMpCgovLS0gTm9ybWFsaXplIHRoZSByZXF1ZXN0IGluc2lkZSBib3RoIGlucHV0IGJpbmRlcnMgb2YgdGhlIGNsb3N1cmUuIC0vCnRoZW9yZW0gc2F0X3JlcXVlc3RfaW5uZXIgKGUgOiBOYXQg4oaSIFYpIChhIGIgOiBOYXQpCiAgICAoaGNhIDogYyDiiaAgYSkgKGhjYiA6IGMg4omgIGIpIChDIHggeSB2IDogVikgOgogICAgU2F0IG1lbSAodXBkYXRlICh1cGRhdGUgKHVwZGF0ZSAodXBkYXRlIGUgYyBDKSBiIHkpIGEgeCkgYSB2KQogICAgICAocmVxdWVzdEZvcm11bGEgYiBjIG0pIOKGlAogICAgICBOZWdhdGl2ZVJlcXVlc3QgbWVtIChtYXRyaXggbWVtIGUgYSBiIG0pIEMgdiA6PSBieQogIGFwcGx5IG5vcm1hbGl6ZV9yZXF1ZXN0IG1lbSBtIF8gYiBjIEMgKGZ1biB6ID0+IG1hdHJpeCBtZW0gZSBhIGIgbSB2IHopIGhjYgogIMK3IHNpbXAgW3VwZGF0ZSwgaGNhLCBoY2JdCiAgwrcgZXhhY3Qgc2F0X21hdHJpeF9pbm5lciBtZW0gbSBjIGhtIGUgYSBiIEMgeCB5IHYKCi8tLSBUaGUgcmVzcG9uc2UgYXNrcyBmb3IgcmVxdWVzdHMgb2YgYWxsIHN1YnNldHMgb2YgdGhlIGN1cnJlbnQgb3V0cHV0IHkuIC0vCnRoZW9yZW0gc2F0X3Jlc3BvbnNlIChlIDogTmF0IOKGkiBWKSAoYSBiIDogTmF0KQogICAgKGhhYiA6IGEg4omgIGIpIChoY2EgOiBjIOKJoCBhKSAoaGNiIDogYyDiiaAgYikgKEMgeCB5IDogVikgOgogICAgU2F0IG1lbSAodXBkYXRlICh1cGRhdGUgKHVwZGF0ZSBlIGMgQykgYiB5KSBhIHgpCiAgICAgIChyZXNwb25zZUZvcm11bGEgYSBiIGMgbSkg4oaUCiAgICAgIOKIgCB2LCBTdWJzZXQgbWVtIHYgeSDihpIgTmVnYXRpdmVSZXF1ZXN0IG1lbSAobWF0cml4IG1lbSBlIGEgYiBtKSBDIHYgOj0gYnkKICBjb25zdHJ1Y3RvcgogIMK3IGludHJvIGggdiBodgogICAgZXhhY3QgKHNhdF9yZXF1ZXN0X2lubmVyIG1lbSBtIGMgaG0gZSBhIGIgaGNhIGhjYiBDIHggeSB2KS5tcAogICAgICAoaCB2ICgoc2F0X3N1YkZvcm11bGEgbWVtIGUgYSBiIGMgaGFiIGhjYSBoY2IgQyB4IHkgdikubXByIGh2KSkKICDCtyBpbnRybyBoIHYgaHYKICAgIGV4YWN0IChzYXRfcmVxdWVzdF9pbm5lciBtZW0gbSBjIGhtIGUgYSBiIGhjYSBoY2IgQyB4IHkgdikubXByCiAgICAgIChoIHYgKChzYXRfc3ViRm9ybXVsYSBtZW0gZSBhIGIgYyBoYWIgaGNhIGhjYiBDIHggeSB2KS5tcCBodikpCgovLS0gVGhlIG5hbWVkIG5lZ2F0aXZlIGNsb3N1cmUgaXMgdGhlIG5vcm1hbGl6ZWQgcHJlZGljYXRlIGNsb3N1cmUuIC0vCnRoZW9yZW0gc2F0X2Nsb3N1cmUgKGUgOiBOYXQg4oaSIFYpIChhIGIgOiBOYXQpCiAgICAoaGFiIDogYSDiiaAgYikgKGhjYSA6IGMg4omgIGEpIChoY2IgOiBjIOKJoCBiKSAoQyA6IFYpIDoKICAgIFNhdCBtZW0gKHVwZGF0ZSBlIGMgQykgKGNsb3N1cmVGb3JtdWxhIGEgYiBjIG0pIOKGlAogICAgICBOZWdhdGl2ZUNsb3N1cmUgbWVtIChtYXRyaXggbWVtIGUgYSBiIG0pIEMgOj0gYnkKICBjb25zdHJ1Y3RvcgogIMK3IGludHJvIGggeSBoeSBoQWxsCiAgICBhcHBseSBoIHkgKGJ5IHNpbXBhIFtTYXQsIHVwZGF0ZSwgaGNiXSB1c2luZyBoeSkKICAgIGludHJvIHggaHgKICAgIGV4YWN0IChzYXRfbWF0cml4X291dGVyIG1lbSBtIGMgaG0gZSBhIGIgaGFiIEMgeCB5KS5tcHIKICAgICAgKGhBbGwgeCAoKHNhdF9yZXNwb25zZSBtZW0gbSBjIGhtIGUgYSBiIGhhYiBoY2EgaGNiIEMgeCB5KS5tcCBoeCkpCiAgwrcgaW50cm8gaCB5IGh5IGhBbGwKICAgIGFwcGx5IGggeSAoYnkgc2ltcGEgW1NhdCwgdXBkYXRlLCBoY2JdIHVzaW5nIGh5KQogICAgaW50cm8geCBoeAogICAgZXhhY3QgKHNhdF9tYXRyaXhfb3V0ZXIgbWVtIG0gYyBobSBlIGEgYiBoYWIgQyB4IHkpLm1wCiAgICAgIChoQWxsIHggKChzYXRfcmVzcG9uc2UgbWVtIG0gYyBobSBlIGEgYiBoYWIgaGNhIGhjYiBDIHggeSkubXByIGh4KSkKCi8tLSBGdWxsIG5hbWVkIHNhZmUtc2VlZCBlcXVpdmFsZW5jZSBhdCB0aGUgb3JpZ2luYWwgcHJpdmF0ZSBiaW5kZXIgYy4gLS8KdGhlb3JlbSBzYXRfc2VlZF9pZmYgKGUgOiBOYXQg4oaSIFYpIChhIGIgOiBOYXQpCiAgICAoaGFiIDogYSDiiaAgYikgKGhjYSA6IGMg4omgIGEpIChoY2IgOiBjIOKJoCBiKSA6CiAgICBTYXQgbWVtIGUgKHNlZWRGb3JtdWxhIGEgYiBjIG0pIOKGlAogICAgICBTZWVkUHJvcCBtZW0gKGZ1biB4IHkgPT4gwqwgU2F0IG1lbSAodXBkYXRlICh1cGRhdGUgZSBhIHgpIGIgeSkgbSkgKGUgYSkgOj0gYnkKICBoYXZlIGhub3JtIDogU2F0IG1lbSBlIChzZWVkRm9ybXVsYSBhIGIgYyBtKSDihpQKICAgICAgTmVnYXRpdmVTZWVkIG1lbSAobWF0cml4IG1lbSBlIGEgYiBtKSAoZSBhKSA6PSBieQogICAgY29uc3RydWN0b3IKICAgIMK3IGludHJvIGggaEFsbAogICAgICBhcHBseSBoCiAgICAgIGludHJvIEMgaENsb3N1cmUgaFJlcXVlc3QKICAgICAgZXhhY3QgaEFsbCBDICgoc2F0X2Nsb3N1cmUgbWVtIG0gYyBobSBlIGEgYiBoYWIgaGNhIGhjYiBDKS5tcCBoQ2xvc3VyZSkKICAgICAgICAoKHNhdF9yZXF1ZXN0X3Jvb3QgbWVtIG0gYyBobSBlIGEgYiBoY2IgQykubXAgaFJlcXVlc3QpCiAgICDCtyBpbnRybyBoIGhBbGwKICAgICAgYXBwbHkgaAogICAgICBpbnRybyBDIGhDbG9zdXJlIGhSZXF1ZXN0CiAgICAgIGV4YWN0IGhBbGwgQyAoKHNhdF9jbG9zdXJlIG1lbSBtIGMgaG0gZSBhIGIgaGFiIGhjYSBoY2IgQykubXByIGhDbG9zdXJlKQogICAgICAgICgoc2F0X3JlcXVlc3Rfcm9vdCBtZW0gbSBjIGhtIGUgYSBiIGhjYiBDKS5tcHIgaFJlcXVlc3QpCiAgZXhhY3QgaG5vcm0udHJhbnMgKG5lZ2F0aXZlU2VlZF9pZmZfc2VlZFByb3AgbWVtIChtYXRyaXggbWVtIGUgYSBiIG0pIChlIGEpKQoKZW5kIEsyMTQuU2FmZVNlZWQK', 'Q218/Frame64Sample.lean': 'bW9kdWxlDQpwdWJsaWMgaW1wb3J0IFEyMTguQ2hlY2tDb3ZlcmFnZTY0DQoNCi8tISBGb3VyIGJvdW5kZWQgY2hlY2tzIGF0IHRoZSBiYXNlNjQgZnJhbWUsIGluY2x1ZGluZyBhbGwgdGhyZWUgYnJhbmNoZXMNCnRoYXQgZXhoYXVzdGVkIHN5bWJvbGljIHBhZGRpbmcgYXQgYmFzZTM4LiBObyBnbG9iYWwgY292ZXJhZ2UgY2xhaW0uIC0vDQpAW2V4cG9zZV0gcHVibGljIHNlY3Rpb24NCm5hbWVzcGFjZSBRMjE4LkZyYW1lNjRTYW1wbGUNCm9wZW4gTTYuU291cmNlIE02LlJ1bnRpbWUNCg0KcHJpdmF0ZSB0aGVvcmVtIHBhdGhfZXFfb2ZfbnRoIChpIDogRmluIDQ3MDIpIChwIDogUGF0aCkgKG9wIDogT3ApDQogICAgKGggOiBNNi5Tb3VyY2UuUGF0aFRyaWUubnRoU2l0ZSBRMjE4LlByb2dyYW0udHJpZSBpLnZhbCA9IHNvbWUg4p+ocCwgb3Din6kpIDoNCiAgICBRMjE4LlByb2dyYW0ucGF0aCBpID0gcCA6PSBieQ0KICBoYXZlIGhwIDo9IFEyMTguUHJvZ3JhbS5wYXRoX2xvb2t1cCBpDQogIHJ3IFtoXSBhdCBocA0KICBleGFjdCAoT3B0aW9uLnNvbWUuaW5qIGhwKS5zeW1tDQoNCmRlZiBwYXRoMjggOiBQYXRoIDo9IFt0cnVlLCBmYWxzZSwgZmFsc2UsIGZhbHNlLCB0cnVlLCBmYWxzZSwgdHJ1ZSwgZmFsc2VdDQoNCnRoZW9yZW0gcGF0aDI4X2V4YWN0IDogUTIxOC5Qcm9ncmFtLnBhdGggMjggPSBwYXRoMjggOj0gYnkNCiAgYXBwbHkgcGF0aF9lcV9vZl9udGggMjggcGF0aDI4ICguaW5jIDgpDQogIGRlY2lkZSAra2VybmVsDQoNCmRlZiBwYXRoMjkgOiBQYXRoIDo9IFt0cnVlLCBmYWxzZSwgZmFsc2UsIGZhbHNlLCB0cnVlLCBmYWxzZSwgdHJ1ZSwgdHJ1ZSwgZmFsc2VdDQoNCnRoZW9yZW0gcGF0aDI5X2V4YWN0IDogUTIxOC5Qcm9ncmFtLnBhdGggMjkgPSBwYXRoMjkgOj0gYnkNCiAgYXBwbHkgcGF0aF9lcV9vZl9udGggMjkgcGF0aDI5ICguaW5jIDYpDQogIGRlY2lkZSAra2VybmVsDQoNCmRlZiBwYXRoNTQxIDogUGF0aCA6PSBbdHJ1ZSwgZmFsc2UsIHRydWUsIGZhbHNlLCB0cnVlLCBmYWxzZSwgZmFsc2UsIHRydWUsIHRydWUsIGZhbHNlLCBmYWxzZSwgdHJ1ZSwgZmFsc2UsIHRydWUsIGZhbHNlLCB0cnVlLCBmYWxzZSwgZmFsc2UsIHRydWUsIGZhbHNlLCB0cnVlLCBmYWxzZSwgdHJ1ZSwgdHJ1ZSwgdHJ1ZSwgdHJ1ZSwgZmFsc2UsIGZhbHNlLCB0cnVlLCB0cnVlLCBmYWxzZSwgdHJ1ZSwgdHJ1ZSwgZmFsc2UsIHRydWUsIGZhbHNlXQ0KDQp0aGVvcmVtIHBhdGg1NDFfZXhhY3QgOiBRMjE4LlByb2dyYW0ucGF0aCA1NDEgPSBwYXRoNTQxIDo9IGJ5DQogIGFwcGx5IHBhdGhfZXFfb2ZfbnRoIDU0MSBwYXRoNTQxICguZGVjIDYpDQogIGRlY2lkZSAra2VybmVsDQoNCmRlZiBwYXRoNTQyIDogUGF0aCA6PSBbdHJ1ZSwgZmFsc2UsIHRydWUsIGZhbHNlLCB0cnVlLCBmYWxzZSwgZmFsc2UsIHRydWUsIHRydWUsIGZhbHNlLCBmYWxzZSwgdHJ1ZSwgZmFsc2UsIHRydWUsIGZhbHNlLCB0cnVlLCBmYWxzZSwgZmFsc2UsIHRydWUsIGZhbHNlLCB0cnVlLCBmYWxzZSwgdHJ1ZSwgdHJ1ZSwgdHJ1ZSwgdHJ1ZSwgZmFsc2UsIGZhbHNlLCB0cnVlLCB0cnVlLCBmYWxzZSwgdHJ1ZSwgdHJ1ZSwgZmFsc2UsIHRydWUsIHRydWUsIGZhbHNlXQ0KDQp0aGVvcmVtIHBhdGg1NDJfZXhhY3QgOiBRMjE4LlByb2dyYW0ucGF0aCA1NDIgPSBwYXRoNTQyIDo9IGJ5DQogIGFwcGx5IHBhdGhfZXFfb2ZfbnRoIDU0MiBwYXRoNTQyICguaW5jIDEpDQogIGRlY2lkZSAra2VybmVsDQoNCmRlZiBwYXRoNTQzIDogUGF0aCA6PSBbdHJ1ZSwgZmFsc2UsIHRydWUsIGZhbHNlLCB0cnVlLCBmYWxzZSwgZmFsc2UsIHRydWUsIHRydWUsIGZhbHNlLCBmYWxzZSwgdHJ1ZSwgZmFsc2UsIHRydWUsIGZhbHNlLCB0cnVlLCBmYWxzZSwgZmFsc2UsIHRydWUsIGZhbHNlLCB0cnVlLCBmYWxzZSwgdHJ1ZSwgdHJ1ZSwgdHJ1ZSwgdHJ1ZSwgZmFsc2UsIGZhbHNlLCB0cnVlLCB0cnVlLCBmYWxzZSwgdHJ1ZSwgdHJ1ZSwgZmFsc2UsIHRydWUsIHRydWUsIHRydWVdDQoNCnRoZW9yZW0gcGF0aDU0M19leGFjdCA6IFEyMTguUHJvZ3JhbS5wYXRoIDU0MyA9IHBhdGg1NDMgOj0gYnkNCiAgYXBwbHkgcGF0aF9lcV9vZl9udGggNTQzIHBhdGg1NDMgKC5jb250aW51ZVRvIDIpDQogIGRlY2lkZSAra2VybmVsDQoNCmRlZiBwYXRoNTQ0IDogUGF0aCA6PSBbdHJ1ZSwgZmFsc2UsIHRydWUsIGZhbHNlLCB0cnVlLCBmYWxzZSwgZmFsc2UsIHRydWUsIHRydWUsIGZhbHNlLCBmYWxzZSwgdHJ1ZSwgZmFsc2UsIHRydWUsIGZhbHNlLCB0cnVlLCBmYWxzZSwgZmFsc2UsIHRydWUsIGZhbHNlLCB0cnVlLCBmYWxzZSwgdHJ1ZSwgdHJ1ZSwgdHJ1ZSwgdHJ1ZSwgZmFsc2UsIGZhbHNlLCB0cnVlLCB0cnVlLCBmYWxzZSwgdHJ1ZSwgdHJ1ZSwgdHJ1ZV0NCg0KdGhlb3JlbSBwYXRoNTQ0X2V4YWN0IDogUTIxOC5Qcm9ncmFtLnBhdGggNTQ0ID0gcGF0aDU0NCA6PSBieQ0KICBhcHBseSBwYXRoX2VxX29mX250aCA1NDQgcGF0aDU0NCAoLmNvbnRpbnVlVG8gMykNCiAgZGVjaWRlICtrZXJuZWwNCg0KdGhlb3JlbSBpbmMyOF9jaGVja2VkIDoNCiAgICBRMjE4LlJ1bnRpbWVDb250cmFjdHMuY2hlY2sgNjAwDQogICAgICDin6hub25lLCBRMjE4LkNoZWNrQ292ZXJhZ2U2NC5yb290RnJhbWUgcGF0aDI4LCBRMjE4LkNoZWNrQ292ZXJhZ2U2NC5yb290RnJhbWUgcGF0aDI5IDAgKC5pbmMgMSnin6kgPSB0cnVlIDo9IGJ5DQogIGRlY2lkZSAra2VybmVsDQoNCnRoZW9yZW0gZGVjNTQxX3plcm9fY2hlY2tlZCA6DQogICAgUTIxOC5SdW50aW1lQ29udHJhY3RzLmNoZWNrIDYwMA0KICAgICAg4p+oc29tZSAoOCwgdHJ1ZSksIFEyMTguQ2hlY2tDb3ZlcmFnZTY0LnJvb3RGcmFtZSBwYXRoNTQxLCBRMjE4LkNoZWNrQ292ZXJhZ2U2NC5yb290RnJhbWUgcGF0aDU0NCAwICgubm9uZSnin6kgPSB0cnVlIDo9IGJ5DQogIGRlY2lkZSAra2VybmVsDQoNCnRoZW9yZW0gZGVjNTQxX3Bvc2l0aXZlX2NoZWNrZWQgOg0KICAgIFEyMTguUnVudGltZUNvbnRyYWN0cy5jaGVjayA2MDANCiAgICAgIOKfqHNvbWUgKDgsIGZhbHNlKSwgUTIxOC5DaGVja0NvdmVyYWdlNjQucm9vdEZyYW1lIHBhdGg1NDEsIFEyMTguQ2hlY2tDb3ZlcmFnZTY0LnJvb3RGcmFtZSBwYXRoNTQyIDEgKC5kZWMgOCnin6kgPSB0cnVlIDo9IGJ5DQogIGRlY2lkZSAra2VybmVsDQoNCnRoZW9yZW0gaW5jNTQyX2NoZWNrZWQgOg0KICAgIFEyMTguUnVudGltZUNvbnRyYWN0cy5jaGVjayA2MDANCiAgICAgIOKfqG5vbmUsIFEyMTguQ2hlY2tDb3ZlcmFnZTY0LnJvb3RGcmFtZSBwYXRoNTQyLCBRMjE4LkNoZWNrQ292ZXJhZ2U2NC5yb290RnJhbWUgcGF0aDU0MyAwICguaW5jIDIp4p+pID0gdHJ1ZSA6PSBieQ0KICBkZWNpZGUgK2tlcm5lbA0KDQplbmQgUTIxOC5GcmFtZTY0U2FtcGxlDQo=', 'SafeSeedSemanticsAudit.lean': 'bW9kdWxlCnB1YmxpYyBpbXBvcnQgQ2hhbXBpb24uSzIxNC5TZW1hbnRpYy5TYWZlU2VlZFNlbWFudGljcwojY2hlY2sgQEsyMTQuU2FmZVNlZWQuc2F0X3JlcXVlc3Rfcm9vdAojcHJpbnQgYXhpb21zIEsyMTQuU2FmZVNlZWQuc2F0X3JlcXVlc3Rfcm9vdAojY2hlY2sgQEsyMTQuU2FmZVNlZWQuc2F0X3JlcXVlc3RfaW5uZXIKI3ByaW50IGF4aW9tcyBLMjE0LlNhZmVTZWVkLnNhdF9yZXF1ZXN0X2lubmVyCiNjaGVjayBASzIxNC5TYWZlU2VlZC5zYXRfcmVzcG9uc2UKI3ByaW50IGF4aW9tcyBLMjE0LlNhZmVTZWVkLnNhdF9yZXNwb25zZQojY2hlY2sgQEsyMTQuU2FmZVNlZWQuc2F0X2Nsb3N1cmUKI3ByaW50IGF4aW9tcyBLMjE0LlNhZmVTZWVkLnNhdF9jbG9zdXJlCiNjaGVjayBASzIxNC5TYWZlU2VlZC5zYXRfc2VlZF9pZmYKI3ByaW50IGF4aW9tcyBLMjE0LlNhZmVTZWVkLnNhdF9zZWVkX2lmZgo=', 'Q218/Frame64SampleAudit.lean': 'bW9kdWxlDQpwdWJsaWMgaW1wb3J0IFEyMTguRnJhbWU2NFNhbXBsZQ0KI3ByaW50IGF4aW9tcyBRMjE4LkZyYW1lNjRTYW1wbGUuaW5jMjhfY2hlY2tlZA0KI3ByaW50IGF4aW9tcyBRMjE4LkZyYW1lNjRTYW1wbGUuZGVjNTQxX3plcm9fY2hlY2tlZA0KI3ByaW50IGF4aW9tcyBRMjE4LkZyYW1lNjRTYW1wbGUuZGVjNTQxX3Bvc2l0aXZlX2NoZWNrZWQNCiNwcmludCBheGlvbXMgUTIxOC5GcmFtZTY0U2FtcGxlLmluYzU0Ml9jaGVja2VkDQojcHJpbnQgYXhpb21zIFEyMTguRnJhbWU2NFNhbXBsZS5wYXRoNTQxX2V4YWN0DQojcHJpbnQgYXhpb21zIFEyMTguRnJhbWU2NFNhbXBsZS5wYXRoNTQyX2V4YWN0DQojcHJpbnQgYXhpb21zIFEyMTguUGFkZGVkRnJhbWUuc2hpZnQNCiNwcmludCBheGlvbXMgUTIxOC5QYWRkZWRGcmFtZS5lZmZlY3QNCiNwcmludCBheGlvbXMgUTIxOC5DaGVja0NvdmVyYWdlNjQudGFyZ2V0X3NvdW5kDQojcHJpbnQgYXhpb21zIFEyMTguQ2hlY2tDb3ZlcmFnZTY0LmNoZWNrZWRfYXQNCg=='}
HASHES={'Champion/K214/Semantic/SafeSeedSemantics.lean': '8c2511bfe16f1494e4e0df1df63426c5070218fa2cf559b59a72bb74e4985ad3', 'Q218/Frame64Sample.lean': 'bef06914c2c0032afc4f533c4a26e0e1fcdbff531164881d57849a6469d08045', 'SafeSeedSemanticsAudit.lean': 'd1eae7f1ef5a35a8e7561ecf9e667525d768dfffb23ae47c541165a940b466b3', 'Q218/Frame64SampleAudit.lean': '3c382aa2731de2b3826f4850934ef615f8a7c3006ec212492adce07cd535b8e9'}

import base64
OUT=Path('C:/K215Proof/Champions20261113/next-lemmas24');OUT.mkdir(parents=True,exist_ok=True)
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
