"""Fresh extraction/replay of all four checks from the 241 proof packet."""
from pathlib import Path
import json,hashlib,subprocess,sys,zipfile,tempfile,shutil
here=Path(__file__).resolve().parent
digest=lambda data:hashlib.sha256(data).hexdigest()
packet=here/'pra241-proof-packet.zip'
node=sys.argv[1]
with tempfile.TemporaryDirectory()as tmp:
 t=Path(tmp)
 with zipfile.ZipFile(packet)as z:
  manifest=json.loads(z.read('MANIFEST.json'))
  for n,v in manifest['files'].items():
   assert not Path(n).is_absolute() and '..'not in Path(n).parts
   data=z.read(n);assert len(data)==v['bytes'] and digest(data)==v['sha256']
   p=t/n;p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(data)
 old=t/'pra243';new=t/'pra241'
 def run(cmd,cwd):return subprocess.run(cmd,cwd=cwd,capture_output=True,check=True,text=True).stdout
 expected=(old/'equation-seeds-check.json').read_bytes()
 run([sys.executable,'-B','check_seeds.py'],old);assert expected==(old/'equation-seeds-check.json').read_bytes()
 reg=json.loads(run([node,'register_check.cjs'],old));assert reg==json.loads((old/'register-replay.json').read_bytes())
 prior=(new/'receipt.json').read_bytes()
 lit=json.loads(run([sys.executable,'-B','check.py'],new));assert (new/'receipt.json').read_bytes()==prior and lit==json.loads(prior)
 neg=json.loads(run([sys.executable,'-B','negative.py'],new));assert neg==json.loads((new/'negative-replay.json').read_bytes())
 proof=(new/'pra241.tex').read_bytes();run([sys.executable,'-B','build_paper.py'],new);assert proof==(new/'pra241.tex').read_bytes()
 report={'zip_sha256':digest(packet.read_bytes()),'files_verified':len(manifest['files'])+1,'all_four_receipts_match':True,'tex_rebuilt_identically':True,'literal_cases':lit['cases'],'source_sites':reg['sites'],'states':lit['working_states']}
(here/'packet-isolated-replay.json').write_bytes((json.dumps(report,indent=2)+'\n').encode());print(json.dumps(report))
