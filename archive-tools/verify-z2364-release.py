from pathlib import Path
import argparse,json,hashlib,shutil,subprocess,sys,tempfile
p=argparse.ArgumentParser();p.add_argument("--node",required=True);p.add_argument("--work-root",required=True);a=p.parse_args()
repo=Path(__file__).resolve().parents[1];work=Path(tempfile.mkdtemp(prefix="z2364-release-",dir=a.work_root))
src=repo/"machines/z2364";dst=work/"machines/z2364"
shutil.copytree(src,dst)
rsrc=repo/"evidence/z2364-independent-review-20261127";rdst=work/"evidence/z2364-independent-review-20261127";shutil.copytree(rsrc,rdst)
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
inputs={}
for sub in ["","research"]:
 for line in (dst/sub/"SHA256SUMS.txt").read_text(encoding="utf-8").splitlines():
  h,rel=line.split("  ",1);assert sha(dst/sub/rel)==h,(sub,rel);inputs[str(Path(sub)/rel)]=h
for name,h in json.loads((rdst/"ADAPTER.json").read_text(encoding="utf-8"))["originals"].items():assert sha(rdst/"originals"/name)==h
checks=[]
jobs=[(dst/"research",["build-header.mjs"]),(dst/"research",["build-header.mjs","--decode"]),(dst/"research",["build-partial.mjs"]),(dst/"research",["check-partial.mjs"]),(dst/"research",["assemble.mjs"]),(rdst,["check-z.mjs"]),(rdst,["compare.mjs"])]
for cwd,args in jobs:
 r=subprocess.run([a.node]+args,cwd=cwd,text=True,capture_output=True);checks.append({"argv":args,"cwd":cwd.relative_to(work).as_posix(),"exit_code":r.returncode,"stdout":r.stdout,"stderr":r.stderr})
 assert r.returncode==0,checks[-1]
outs={}
for name in ["z3096.tm","header-receipt.json","z2700.tm","decoded-header-receipt.json","z2364.tm","partial-certificate.json","partial-receipt.json","z2364.tex"]:
 assert sha(dst/"research"/name)==sha(src/"research"/name),name;outs["machines/z2364/research/"+name]=sha(dst/"research"/name)
for name in ["receipt.json","comparison.json","independent-mask.bin"]:
 assert sha(rdst/name)==sha(rsrc/"originals"/name),name;outs["evidence/z2364-independent-review-20261127/"+name]=sha(rdst/name)
report={"date":"2026-11-27","python":sys.version,"node":subprocess.check_output([a.node,"--version"],text=True).strip(),"inputs":inputs,"checks":checks,"exact_outputs":outs,"scope":"Fresh publication copy. All40 machine inputs and original reviewer pins checked;7 commands regenerate8 machine artifacts and3 independent reviewer outputs exactly."}
(repo/"evidence/z2364-release-reproduction.json").write_bytes((json.dumps(report,indent=2)+"\n").encode())
print(json.dumps({"inputs":len(inputs),"commands":len(checks),"exact_outputs":len(outs)}))
