from pathlib import Path
import argparse,json,hashlib,shutil,subprocess,sys,tempfile
p=argparse.ArgumentParser();p.add_argument("--node",required=True);p.add_argument("--work-root",required=True);a=p.parse_args()
repo=Path(__file__).resolve().parents[1];work=Path(tempfile.mkdtemp(prefix="pra243-release-",dir=a.work_root))
src=repo/"machines/pra243";dst=work/"pra243";shutil.copytree(src,dst)
rsrc=repo/"evidence/pra243-independent-review-20261127";rdst=work/"review";shutil.copytree(rsrc,rdst)
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
candidate=dst/"research/pra243";original=src/"research/pra243"
md=json.loads((candidate/"MANIFEST.json").read_text(encoding="utf-8"));inputs={}
for rel,row in md["files"].items():
 assert sha(candidate/rel)==row["sha256"],rel;inputs["candidate/"+rel]=row["sha256"]
for rel,row in md["draft_inputs_relative_to_lane_root"].items():
 assert sha(dst/rel)==row["sha256"],rel;inputs["draft/"+rel]=row["sha256"]
for rel,row in json.loads((rdst/"MANIFEST.json").read_text(encoding="utf-8"))["files"].items():
 assert sha(rdst/rel)==row["sha256"],rel;inputs["review/"+rel]=row["sha256"]
jobs=[(candidate,[sys.executable,"-B","check_seeds.py"],None),
(candidate,[a.node,"register_check.cjs"],"register-replay.json"),
(candidate,[sys.executable,"-B","literal_check.py"],"literal-replay.json"),
(candidate,[sys.executable,"-B","negative_controls.py"],"negative-replay.json"),
(rdst,[sys.executable,"-B","check_independent.py"],None),
(rdst,[sys.executable,"-B","check_horn.py"],None)]
checks=[];outs={}
for cwd,argv,expected in jobs:
 r=subprocess.run(argv,cwd=cwd,text=True,capture_output=True)
 checks.append({"cwd":cwd.relative_to(work).as_posix(),"argv":argv,"exit_code":r.returncode,"stdout":r.stdout,"stderr":r.stderr})
 assert r.returncode==0,checks[-1]
 if expected:
  normalized=(json.dumps(json.loads(r.stdout),indent=2)+"\n").encode()
  assert normalized==(original/expected).read_bytes(),expected
  outs["candidate/"+expected]=hashlib.sha256(normalized).hexdigest()
assert sha(candidate/"equation-seeds-check.json")==sha(original/"equation-seeds-check.json")
outs["candidate/equation-seeds-check.json"]=sha(candidate/"equation-seeds-check.json")
for name in ["receipt.json","horn-receipt.json"]:
 assert sha(rdst/name)==sha(rsrc/name),name;outs["review/"+name]=sha(rdst/name)
for rel,h in inputs.items():
 prefix,name=rel.split("/",1);place={"candidate":candidate,"draft":dst,"review":rdst}[prefix]
 assert sha(place/name)==h,rel
report={"date":"2026-11-27","python":sys.version,"node":subprocess.check_output([a.node,"--version"],text=True).strip(),"inputs":inputs,"checks":checks,"exact_outputs":outs,"scope":"Fresh publication copy. 48 candidate files, three drafting inputs and 19 independent-review files checked; four portable implementation/seed commands plus two independent mathematical certificate checkers. Six output receipts match exactly. No whole-theorem Lean or executable uniform Hilbert translator is claimed."}
(repo/"evidence/pra243-release-reproduction.json").write_bytes((json.dumps(report,indent=2)+"\n").encode())
print(json.dumps({"inputs":len(inputs),"commands":len(checks),"exact_receipts":len(outs)}))
