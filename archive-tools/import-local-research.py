from pathlib import Path
import argparse, hashlib, json, re, shutil, urllib.request
ap=argparse.ArgumentParser(); ap.add_argument("--workspace",required=True); ap.add_argument("--historical",required=True); ap.add_argument("--repo",required=True); a=ap.parse_args()
root=Path(a.workspace).resolve(); repo=Path(a.repo).resolve()
assert repo.parent==root and repo.name=="busy-beaver-release"
names=["consistency-calculus-20261119","goal-resume-20261127","pa184-20261127","q183-20261127","q218-baseline-20261127","q218-review-20261127","nf-replication-20261119","nf-handoff-update-20261119","nf-interp-20261126-audit","zf191-20261127"]
scopes=[(root/n,n) for n in names]+[(Path(a.historical).resolve(),"k215-optimization")]
excluded={".git",".lake","node_modules","__pycache__",".aws",".codex",".agents","vendor","packages","reference","baseline"}
exts={".md",".txt",".tex",".py",".cjs",".js",".mjs",".json",".tm",".lean",".qil",".qilb",".ndjson",".toml",".csv",".tsv"}
badname=re.compile(r"transcript|conversation|chatlog|rollout|commentary|credentials|secrets|api[-_]?keys|access[-_]?tokens",re.I)
secret=re.compile(rb"(?<![A-Za-z0-9])(?:github_pat_[A-Za-z0-9_]{30,}|gh[pousr]_[A-Za-z0-9]{30,}|AKIA[A-Z0-9]{16}|sk-proj-[A-Za-z0-9_-]{25,})")
rows=[]; skipped=[]
for base,label in scopes:
 if not base.is_dir(): skipped.append({"path":label,"reason":"missing scope"}); continue
 for f in sorted(base.rglob("*")):
  rel=f.relative_to(base)
  if any(x in excluded for x in rel.parts) or f.is_symlink() or not f.is_file(): continue
  if f.suffix.lower() not in exts: continue
  dest="research-notes/"+label+"/"+rel.as_posix()
  if badname.search(str(rel)): skipped.append({"path":dest,"reason":"conversation/credential filename"});continue
  if f.stat().st_size>8_000_000: skipped.append({"path":dest,"reason":"over 8 MB; inspect separately"});continue
  raw=f.read_bytes()
  if secret.search(raw): skipped.append({"path":dest,"reason":"credential-pattern requires review"});continue
  if re.search(rb"(?m)^\s*\[ordinal [0-9]+|^conversation-[0-9]+\.txt ",raw): skipped.append({"path":dest,"reason":"conversation export/index"});continue
  out=repo/dest
  assert out.resolve().is_relative_to(repo/"research-notes")
  out.parent.mkdir(parents=True,exist_ok=True);out.write_bytes(raw)
  rows.append({"path":dest,"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest()})
certs=[
("nf-bb173/NF173_Portable_Verification.zip","7395a3beec371b0970c872ec224c70422183d4c3351eb8c60e4cd66c3fdc8200"),
("nf-axcount-bb182/NF_AxCount_182_verified.zip","4e2ab88ed5027ff4bcef425b11a0f41db778c1914930c7a4e578c56f5262f452")]
for path,expected in certs:
 url="https://raw.githubusercontent.com/wlad-svennik/notes/caf3f80fb0b40beeade8ba7a61095d372c2c4462/"+path
 raw=urllib.request.urlopen(url,timeout=90).read(); actual=hashlib.sha256(raw).hexdigest()
 assert actual==expected,(path,actual)
 out=repo/"upstream/wlad-svennik/notes"/path;out.parent.mkdir(parents=True,exist_ok=True);out.write_bytes(raw)
 rows.append({"path":out.relative_to(repo).as_posix(),"bytes":len(raw),"sha256":actual})
for name in ["pa184.tex","pa184.pdf","pa184.log"]:
 src=root/"pa184-20261127/protocol-a"/name
 out=repo/"research-notes/pa184/construction/protocol-a"/name
 raw=src.read_bytes();out.write_bytes(raw)
 rows.append({"path":out.relative_to(repo).as_posix(),"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest()})
manifest={"date":"2026-11-27","scope":"Research snapshots, not new proof acceptance. Excludes conversation exports, credentials, build dependencies and vendored/reference trees.","files":rows,"skipped":skipped}
out=repo/"evidence/local-archive-manifest.json";out.write_text(json.dumps(manifest,indent=2),encoding="utf-8")
print(json.dumps({"files":len(rows),"bytes":sum(x["bytes"] for x in rows),"skipped":skipped}))
