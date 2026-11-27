from pathlib import Path
import hashlib,subprocess,urllib.request,zipfile,shutil,os
R=Path('C:/K215Proof/BB196');archive=R/'curl-8.23.0_9-win64-mingw.zip'
url='https://curl.se/windows/dl-8.23.0_9/curl-8.23.0_9-win64-mingw.zip';expected='89cb71930f4242d884e8e349463455932ab1d089b20f4f99318261a3cbff9167'
data=archive.read_bytes() if archive.is_file() else urllib.request.urlopen(url,timeout=60).read(20*1024*1024);assert hashlib.sha256(data).hexdigest()==expected;archive.write_bytes(data)
with zipfile.ZipFile(archive)as z:
 assert all(not Path(x.filename).is_absolute() and '..'not in Path(x.filename).parts for x in z.infolist());z.extractall(R/'tools')
exe=R/'tools/curl-8.23.0_9-win64-mingw/bin/curl.exe';assert exe.is_file()
cache=R/'cache';cache.mkdir(exist_ok=True);selected=cache/'curl-7.88.1';shutil.copy2(exe,selected);ca=urllib.request.urlopen('https://curl.se/ca/cacert-2026-11-05.pem',timeout=30).read(1024*1024);assert hashlib.sha256(ca).hexdigest()=='427c064216761a1e72a8b30f0d954d08cb6e4435a82091fb865afd20c8497285';(cache/'curl-ca-bundle.crt').write_bytes(ca);assert hashlib.sha256(exe.read_bytes()).digest()==hashlib.sha256(selected.read_bytes()).digest();exe=selected;os.environ['CURL_CA_BUNDLE']=str(cache/'curl-ca-bundle.crt');print(subprocess.check_output([str(exe),'--version'],text=True),flush=True)
r=subprocess.run([str(exe),'--head','--connect-timeout','10','--max-time','20','https://cache.mathlib.org/mathlib4-master'],stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True);print(r.stdout,flush=True);assert r.returncode==0,r.returncode
(R/'curl-transport-ready.txt').write_text('Exact Cache.IO selected path: '+str(exe)+'\nOfficial8.23.0_9 binary, SHA-verified archive; HTTPS smoke returncode0; CA bundle enabled.\n'+r.stdout);print('CA_VERIFIED_CURL_TRANSPORT_READY',flush=True)
