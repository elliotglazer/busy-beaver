from pathlib import Path
import hashlib,json,re,subprocess
repo=Path(__file__).resolve().parent
root=repo.parent
git=r"C:\Program Files\Git\cmd\git.exe"
subprocess.run([git,"config","core.autocrlf","false"],cwd=repo,check=True)
mp=repo/"evidence/local-archive-manifest.json"
d=json.loads(mp.read_text(encoding="utf-8-sig"))
rows={x["path"]:x for x in d["files"]}
tracked=subprocess.check_output([git,"ls-files","-z"],cwd=repo).decode().split("\0")
tracked=[x for x in tracked if x]
proc=subprocess.run([git,"cat-file","--batch"],cwd=repo,input="".join("HEAD:"+p+"\n" for p in tracked).encode(),stdout=subprocess.PIPE,check=True)
data=proc.stdout; pos=0; restored=[]
for name in tracked:
 end=data.index(b"\n",pos); header=data[pos:end].split(); size=int(header[-1]); raw=data[end+1:end+1+size]; pos=end+size+2
 out=repo/name
 if name in rows or not out.exists(): continue
 old=out.read_bytes()
 if old!=raw and old.replace(b"\r\n",b"\n")==raw:
  out.write_bytes(raw);restored.append(name)
secret=re.compile(rb"(?<![A-Za-z0-9])(?:github_pat_[A-Za-z0-9_]{30,}|gh[pousr]_[A-Za-z0-9]{30,}|AKIA[A-Z0-9]{16}|sk-proj-[A-Za-z0-9_-]{25,})")
def copy(src,dest):
 raw=src.read_bytes()
 assert not secret.search(raw),str(src)
 out=repo/dest;out.parent.mkdir(parents=True,exist_ok=True);out.write_bytes(raw)
 rows[dest]={"path":dest,"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest()}
extra=["lanes/k214-lean/dense-meaning-transcription.json","lanes/pra-machine/pra12-induction-witness.json","lanes/pra-machine/pra12-multi-congruence.json","lanes/pra-machine/pra12-witness-defect.json"]
historical=Path(r"C:\Users\glaze\Documents\Codex\2026-11-12\k215-optimization")
for name in extra: copy(historical/name,"research-notes/k215-optimization/"+name)
for name in ["pa184-20261127","q183-20261127","q218-baseline-20261127","q218-review-20261127"]:
 for p in sorted((root/name).rglob("*")):
  if not p.is_file() or p.suffix not in {".md",".tex",".json",".py",".cjs",".ndjson",".tm"} or "__pycache__" in p.parts: continue
  copy(p,"research-notes/"+name+"/"+p.relative_to(root/name).as_posix())
d["files"]=sorted(rows.values(),key=lambda x:x["path"])
d["recovered_after_review"]=["research-notes/k215-optimization/"+p for p in extra]
d["scope"]+=" Original bytes are preserved, including mixed line-ending conventions. Agent drafts are archived without upgrading their proof status."
mp.write_text(json.dumps(d,indent=2)+"\n",encoding="utf-8",newline="\n")
(repo/".gitattributes").write_text("# Preserve exact bytes of pinned tables, inputs and research evidence.\n* -text\n",encoding="utf-8",newline="\n")
report={"restored_checkout_line_endings":len(restored),"recovered_data_files":len(extra),"files":len(rows),"bytes":sum(x["bytes"] for x in rows.values())}
(repo/"evidence/import-preparation.json").write_text(json.dumps(report,indent=2)+"\n",encoding="utf-8")
print(json.dumps(report))

