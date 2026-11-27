from pathlib import Path
import argparse,json,hashlib,shutil,tempfile,subprocess,time
ap=argparse.ArgumentParser()
for key in ['source','work-root','node','out']:ap.add_argument('--'+key,required=True)
a=ap.parse_args();s=Path(a.source).resolve();sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
pin='a4b9e4e176fd844c20ee66209861deb3672fb4781fec3d5680aeeaaed1fa159c'
assert sha(s/'SHA256SUMS.json')==pin
files=json.loads((s/'SHA256SUMS.json').read_text(encoding='utf-8'))['files']
work=Path(tempfile.mkdtemp(prefix='efa1922-root-release-',dir=a.work_root))
for name,meta in files.items():
 src=(s/name).resolve();dst=(work/name).resolve()
 assert src.is_relative_to(s) and dst.is_relative_to(work.resolve())
 assert sha(src)==meta['sha256'],name
 dst.parent.mkdir(parents=True,exist_ok=True);shutil.copy2(src,dst)
shutil.copy2(s/'SHA256SUMS.json',work/'SHA256SUMS.json')
checks=[]
for job in ['build.mjs','semantic.mjs','independent.mjs','verify-corruptions.mjs']:
 start=time.monotonic();p=subprocess.run([a.node,job],cwd=work,capture_output=True,text=True)
 row={'command':['node',job],'exit_code':p.returncode,'seconds':time.monotonic()-start,'stdout':p.stdout,'stderr':p.stderr};checks.append(row)
 Path(a.out).write_text(json.dumps({'work':str(work),'complete':False,'checks':checks},indent=2)+'\n',encoding='utf-8')
 assert p.returncode==0,row
 print(json.dumps({'job':job,'passed':True,'seconds':round(row['seconds'],2)}),flush=True)
for name,meta in files.items():assert sha(work/name)==meta['sha256'],(name,'changed by reproduction')
Path(a.out).write_text(json.dumps({'kind':'efa1922','work':str(work),'node_version':subprocess.check_output([a.node,'--version'],text=True).strip(),'manifest_sha256':pin,'input_files':len(files),'checks':checks,'all_manifest_files_unchanged':True,'complete':True},indent=2)+'\n',encoding='utf-8')
print(json.dumps({'kind':'efa1922','complete':True,'input_files':len(files),'checks':len(checks)}),flush=True)
