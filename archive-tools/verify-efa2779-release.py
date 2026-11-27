from pathlib import Path
import argparse,json,hashlib,shutil,subprocess,sys,tempfile
p=argparse.ArgumentParser();p.add_argument("--node",required=True);p.add_argument("--work-root",required=True);a=p.parse_args()
repo=Path(__file__).resolve().parents[1];work=Path(tempfile.mkdtemp(prefix="efa2779-release-",dir=a.work_root))
src=repo/"machines/efa2779";dst=work/"efa2779";shutil.copytree(src,dst)
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
inputs={}
for sub in ["","reduced","release-volume"]:
 mf=dst/sub/"SHA256SUMS.json"
 for name,row in json.loads(mf.read_text(encoding="utf-8"))["files"].items():
  assert sha(dst/sub/name)==row["sha256"],(sub,name)
  inputs[(Path(sub)/name).as_posix()]=row["sha256"]
checks=[]
jobs=[["build-header.mjs"],["build-header.mjs","--decode"],["build-partial.mjs"],["check-partial.mjs"],["check-final-quotient.mjs"],["independent-review/check-local.mjs"]]
for args in jobs:
 r=subprocess.run([a.node]+args,cwd=dst/"reduced",text=True,capture_output=True)
 checks.append({"argv":args,"exit_code":r.returncode,"stdout":r.stdout,"stderr":r.stderr})
 assert r.returncode==0,checks[-1]
outs={}
for name in ["efa3546.tm","header-receipt.json","efa3179.tm","decoded-header-receipt.json","efa2779.tm","partial-certificate.json","partial-receipt.json","independent-review/receipt-local.json"]:
 assert sha(dst/"reduced"/name)==sha(src/"reduced"/name),name
 outs[name]=sha(dst/"reduced"/name)
for name,h in inputs.items():assert sha(dst/name)==h,("changed input or output",name)
report={"date":"2026-11-27","python":sys.version,"node":subprocess.check_output([a.node,"--version"],text=True).strip(),"inputs":inputs,"checks":checks,"exact_outputs":outs,"scope":"Fresh publication copy; all 125 frozen baseline, reduction, and complete-volume files verified. Six commands regenerate eight exact outputs. The previously released baseline is unchanged; this replay covers the new physical compiler and independent coverage checker."}
(repo/"evidence/efa2779-release-reproduction.json").write_bytes((json.dumps(report,indent=2)+"\n").encode())
print(json.dumps({"inputs":len(inputs),"commands":len(checks),"exact_outputs":len(outs)}))
