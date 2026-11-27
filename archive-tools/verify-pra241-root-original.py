from pathlib import Path
import zipfile,json,hashlib,tempfile,subprocess,sys
r=Path(r'C:\Users\glaze\.codex\visualizations\2026\10\17\01a14846-7b43-7992-86f1-860f7b735194')
archive=r/'pra-champion-20261127/research/pra241/pra241-proof-packet.zip'
assert hashlib.sha256(archive.read_bytes()).hexdigest()=='1cd53ad6e728b6f9e3504f62f66f716dc348bd7fde8f245b50632d7b42edfe6c'
work=Path(tempfile.mkdtemp(prefix='pra241-root-replay-',dir=r))
with zipfile.ZipFile(archive) as z:
 for n in z.namelist():
  p=(work/n).resolve()
  assert p.is_relative_to(work.resolve()) and not n.startswith(('/', '\\\\'))
 z.extractall(work)
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
m=json.loads((work/'MANIFEST.json').read_text())
for n,v in m['files'].items():assert sha(work/n)==v['sha256'] and (work/n).stat().st_size==v['bytes'],n
node=r'C:\Program Files\WindowsApps\OpenAI.CodexPrimaryRuntime.v26-1123-915-0_26.1123.915.0_x64__3k8sg7r9htsxt\dependencies\node\\bin\\node.exe'
jobs=[('pra243',[sys.executable,'-B','check_seeds.py'],'pra243/equation-seeds-check.json',False),('pra243',[node,'register_check.cjs'],'pra243/register-replay.json',True),('pra241',[sys.executable,'-B','check.py'],'pra241/receipt.json',False),('pra241',[sys.executable,'-B','negative.py'],'pra241/negative-replay.json',True)]
checks=[]
for cwd,argv,receipt,stdout in jobs:
 p=subprocess.run(argv,cwd=work/cwd,capture_output=True,text=True)
 checks.append(dict(cwd=cwd,argv=argv,exit_code=p.returncode,stdout=p.stdout,stderr=p.stderr))
 assert p.returncode==0,checks[-1]
 if stdout:
  data=(json.dumps(json.loads(p.stdout),indent=2)+chr(10)).encode()
  assert hashlib.sha256(data).hexdigest()==m['files'][receipt]['sha256'],receipt
 else:assert sha(work/receipt)==m['files'][receipt]['sha256'],receipt
# An independent traversal checks every literal quotient equation.
def tm(path):
 rows={}
 for line in path.read_text().splitlines():
  if not line.strip() or line.startswith('#'):continue
  q,b,w,d,t=line.split();rows[int(q),int(b)]=(int(w),d,int(t))
 return rows
s=tm(work/'pra241/edited-native.tm');d=tm(work/'pra241/machine.tm')
pi={74:0,254:241};queue=[74]
for q in queue:
 for b in [0,1]:
  w,move,t=s[q,b];w2,move2,t2=d[pi[q],b]
  assert (w,move)==(w2,move2)
  if t in pi:assert pi[t]==t2
  else:pi[t]=t2;queue.append(t)
assert len(pi)==244 and len(set(pi.values()))==242
classes={v:sorted(q for q,x in pi.items() if x==v) for v in set(pi.values())}
assert sorted(v for v in classes.values() if len(v)>1)==[[519,1307],[577,578]]
assert [q for q,v in pi.items() if v==241]==[254]
for n,v in m['files'].items():assert sha(work/n)==v['sha256'],n
out={'date':'2026-11-27','archive_sha256':sha(archive),'manifest_sha256':sha(work/'MANIFEST.json'),'work_directory':str(work),'input_files':len(m['files']),'checks':checks,'quotient':{'expanded_working':243,'dense_working':241,'rows':482,'merged_classes':[[519,1307],[577,578]],'halt_fiber':[254]},'unchanged_after_checks':True}
(r/'pra241-root-reproduction.json').write_text(json.dumps(out,indent=2)+chr(10),encoding='utf8')
print(json.dumps({'work':str(work),'inputs':len(m['files']),'checks':len(checks),'merged_classes':out['quotient']['merged_classes']}))
