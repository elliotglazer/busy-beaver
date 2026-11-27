from pathlib import Path
import argparse,json,hashlib,shutil,tempfile,subprocess,time
ap=argparse.ArgumentParser();ap.add_argument('--source',required=True);ap.add_argument('--work-root',required=True);ap.add_argument('--node',required=True);ap.add_argument('--kind',choices=['efa2120','z1739'],required=True);ap.add_argument('--out',required=True);a=ap.parse_args()
s=Path(a.source); mname='SHA256SUMS.json' if a.kind=='efa2120' else 'SHA256SUMS.txt'
pin={'efa2120':'4958c8f8d1b41d1e78ef3115120583ba49811c366fe3de622e91b1bdba9f2114','z1739':'8ce6773eb45c15a4a2e4ed6864ce9209af970fb3c3b7f612a9a069971db5c109'}[a.kind]
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
assert sha(s/mname)==pin
if a.kind=='efa2120': files={n:v['sha256'] for n,v in json.loads((s/mname).read_text())['files'].items()}
else: files={line.split(maxsplit=1)[1].lstrip('*'):line.split(maxsplit=1)[0] for line in (s/mname).read_text().splitlines() if line.strip()}
work=Path(tempfile.mkdtemp(prefix=a.kind+'-root-release-',dir=a.work_root))
for n,h in files.items():
 p=s/n;target=(work/n).resolve();assert target.is_relative_to(work.resolve());assert sha(p)==h,(n,'source mismatch')
 target.parent.mkdir(parents=True,exist_ok=True);shutil.copy2(p,target)
shutil.copy2(s/mname,work/mname)
jobs=['build.mjs','verify-semantics.mjs','verify-physical.mjs'] if a.kind=='efa2120' else ['build-release.mjs','semantic.mjs','physical.mjs','mask-compare.mjs','negative.mjs','assemble.mjs']
checks=[]
for job in jobs:
 start=time.monotonic();p=subprocess.run([a.node,job],cwd=work,capture_output=True,text=True)
 row={'command':['node',job],'exit_code':p.returncode,'seconds':time.monotonic()-start,'stdout':p.stdout,'stderr':p.stderr};checks.append(row)
 Path(a.out).write_text(json.dumps({'work':str(work),'checks':checks,'complete':False},indent=2)+'\n',encoding='utf8')
 assert p.returncode==0,row
 print(json.dumps({'job':job,'passed':True,'seconds':round(row['seconds'],2)}),flush=True)
for n,h in files.items():assert sha(work/n)==h,(n,'changed by reproduction')
Path(a.out).write_text(json.dumps({'kind':a.kind,'work':str(work),'node_version':subprocess.check_output([a.node,'--version'],text=True).strip(),'manifest_sha256':pin,'input_files':len(files),'checks':checks,'all_manifest_files_unchanged':True,'complete':True},indent=2)+'\n',encoding='utf8')
print(json.dumps({'kind':a.kind,'complete':True,'input_files':len(files),'checks':len(checks)}),flush=True)
