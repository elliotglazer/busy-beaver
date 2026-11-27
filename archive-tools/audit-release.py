from pathlib import Path
import json,hashlib,subprocess,sys,time
repo=Path(__file__).resolve().parent
manifest=json.loads((repo/"evidence/local-archive-manifest.json").read_text(encoding="utf-8-sig"))
mismatch=[]
for x in manifest["files"]:
 p=repo/x["path"]
 if not p.exists() or hashlib.sha256(p.read_bytes()).hexdigest()!=x["sha256"]: mismatch.append(x["path"])
assert not mismatch,mismatch
result={"date":"2026-11-27","manifest_files":len(manifest["files"]),"manifest_bytes":sum(x["bytes"] for x in manifest["files"]),"hash_mismatches":mismatch,"q_fixture_checks":[]}
for name in ["q218-baseline-20261127/dominant_syntax.py","q183-20261127/object_chart_checks.py","q183-20261127/axiom_corpus_checks.py","q183-20261127/label_collapse_checks.py","q183-20261127/solution_fragment.py"]:
 p=repo/"research-notes"/name
 start=time.monotonic()
 try:
  r=subprocess.run([sys.executable,str(p)],cwd=repo,capture_output=True,text=True,encoding="utf-8",timeout=120)
  row={"command":"python research-notes/"+name,"exit_code":r.returncode,"elapsed_seconds":round(time.monotonic()-start,3),"stdout":r.stdout,"stderr":r.stderr}
 except subprocess.TimeoutExpired:
  row={"command":"python research-notes/"+name,"timeout_seconds":120}
 result["q_fixture_checks"].append(row)
 print(json.dumps({"check":name,"exit_code":row.get("exit_code"),"elapsed_seconds":row.get("elapsed_seconds")}),flush=True)
out=repo/"evidence/fresh-checkout-audit.json"
out.write_text(json.dumps(result,indent=2)+"\n",encoding="utf-8")
print(json.dumps({"manifest":"PASS","files":result["manifest_files"],"checks":len(result["q_fixture_checks"])}))

