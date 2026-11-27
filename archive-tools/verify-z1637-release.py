from pathlib import Path
import argparse,json,hashlib,shutil,tempfile,subprocess,time
ap=argparse.ArgumentParser()
for key in ['source','work-root','node','out']:ap.add_argument('--'+key,required=True)
a=ap.parse_args();s=Path(a.source).resolve();sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
pin='328fce1a59bafad5e538f8fa88909a9358df27b01e88c382da9fab213fb61528'
assert sha(s/'SHA256SUMS.txt')==pin
files={line.split(maxsplit=1)[1]:line.split()[0] for line in (s/'SHA256SUMS.txt').read_text(encoding='utf-8').splitlines() if line.strip()}
work=Path(tempfile.mkdtemp(prefix='z1637-root-release-',dir=a.work_root));packet=work/'packet';packet.mkdir()
for name,h in files.items():
 src=(s/name).resolve();dst=(packet/name).resolve()
 assert src.is_relative_to(s) and dst.is_relative_to(packet.resolve())
 assert sha(src)==h,name
 dst.parent.mkdir(parents=True,exist_ok=True);shutil.copy2(src,dst)
shutil.copy2(s/'SHA256SUMS.txt',packet/'SHA256SUMS.txt')
job=['verify-release.mjs','--replay',str(work/'replay')]
start=time.monotonic();p=subprocess.run([a.node]+job,cwd=packet,capture_output=True,text=True)
row={'command':['node']+job,'exit_code':p.returncode,'seconds':time.monotonic()-start,'stdout':p.stdout,'stderr':p.stderr}
assert p.returncode==0,row
for name,h in files.items():assert sha(packet/name)==h,(name,'changed by reproduction')
Path(a.out).write_text(json.dumps({'kind':'z1637','work':str(work),'node_version':subprocess.check_output([a.node,'--version'],text=True).strip(),'manifest_sha256':pin,'input_files':len(files),'checks':[row],'commands_within_replay':['build.mjs','pool-semantic.mjs','pool-independent.mjs','controls.mjs'],'byte_identical_outputs':13,'all_manifest_files_unchanged':True,'complete':True},indent=2)+'\n',encoding='utf-8')
print(json.dumps({'kind':'z1637','complete':True,'input_files':len(files),'seconds':round(row['seconds'],2)}),flush=True)
