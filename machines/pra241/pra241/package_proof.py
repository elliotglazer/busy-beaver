"""Package the complete standalone PRA241 paper, source application and checkers."""
from pathlib import Path
import json,hashlib,zipfile
here=Path(__file__).resolve().parent;old=here.parent/'pra243'
def info(data):return dict(bytes=len(data),sha256=hashlib.sha256(data).hexdigest())
files={}
for n in ('machine.tm','edited-native.tm','check.py','negative.py','build_paper.py','pra241.tex','pra241.pdf','pra241.log','receipt.json','package_proof.py'):
 files['pra241/'+n]=(here/n).read_bytes()
for n in ('check_seeds.py','equation_checker.py','equation-seeds.json','equation-seeds-check.json','register_check.cjs','register-replay.json','native/source.sites.json','native/startup.json','native/machine.native.tm','protocol-a-candidate/pra243.tex'):
 files['pra243/'+n]=(old/n).read_bytes()
files['README.md']=b"""# PRA241 ordinary consistency candidate

The 24-page integrated paper proves the proposed PRA-internal equivalence between ordinary Con(PRA) and nonhalting of the included literal 241-state table. It prints the six decoder edits, proof of the 243-to-241 quotient, full register-site semantics, physical bounds and ordinary proof transformations. Independent review of this new table is pending.

From the pra241 directory run:

    python -B ../pra243/check_seeds.py
    node ../pra243/register_check.cjs
    python -B check.py
    python -B negative.py

Use stock Python and Node with assertions enabled. The latter two check 482 dense working rows, six exact changes to the original sparse table, all 5,117 symbolic dispatch cases, both 128,704-step blank startups and a deliberately corrupted accepting row. The paper expands every symbolic case into actual flat physical histories. The unchanged source-level proof is included in full.

Optional: run python -B build_paper.py and compile pra241.tex twice with pdflatex. The predecessor TeX is supplied solely as the reproducible source of the revised manuscript.
"""
files['pra241/negative-replay.json']=(json.dumps({'changed_dense_halt_row':27,'changed_native_halt_row':68,'semantic_rejection':'entered a marked decrement with no decrement branch annotation'},indent=2)+'\n').encode()
files['MANIFEST.json']=(json.dumps({'status':'PRA241 candidate, independent table-transfer review pending','files':{n:info(v)for n,v in sorted(files.items())}},indent=2)+'\n').encode()
assert info(files['pra241/machine.tm'])['sha256']=='7da395ee134e50b7c323fdb335e220ffbd5193a61f1469546e95094b849eaf33'
archive=here/'pra241-proof-packet.zip'
with zipfile.ZipFile(archive,'w')as z:
 for n,v in sorted(files.items()):
  i=zipfile.ZipInfo(n,(2026,11,27,0,0,0));i.compress_type=zipfile.ZIP_DEFLATED;z.writestr(i,v)
with zipfile.ZipFile(archive)as z:
 assert z.testzip()is None and set(z.namelist())==set(files)
 for n,v in files.items():assert z.read(n)==v
print(json.dumps({'packet':info(archive.read_bytes()),'manifest':info(files['MANIFEST.json']),'tex':info(files['pra241/pra241.tex']),'pdf':info(files['pra241/pra241.pdf']),'files':len(files)},indent=2))
