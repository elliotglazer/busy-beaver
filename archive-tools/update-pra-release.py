from pathlib import Path
import hashlib,json,re
ROOT=Path(r"C:\Users\glaze\.codex\visualizations\2026\10\17\01a14846-7b43-7992-86f1-860f7b735194")
REPO=ROOT/"busy-beaver-release"
scopes=["pa184-20261127","q183-20261127","q218-baseline-20261127","q218-review-20261127","q218-blocks-20261127","q218-interface-20261127"]
allowed={".md",".txt",".tex",".py",".cjs",".js",".mjs",".json",".tm",".lean",".qil",".qilb",".ndjson",".toml",".csv",".tsv"}
excluded={".git",".lake","node_modules","__pycache__",".aws",".codex",".agents","vendor","packages","reference","baseline","pdf-preview","pdf-release"}
badname=re.compile(r"transcript|conversation|chatlog|rollout|commentary|credentials|secrets|api[-_]?keys|access[-_]?tokens",re.I)
secret=re.compile(rb"(?<![A-Za-z0-9])(?:github_pat_[A-Za-z0-9_]{30,}|gh[pousr]_[A-Za-z0-9]{30,}|AKIA[A-Z0-9]{16}|sk-proj-[A-Za-z0-9_-]{25,})")
manifest=REPO/"evidence/local-archive-manifest.json"
m=json.loads(manifest.read_text(encoding="utf-8-sig"))
index={x["path"]:x for x in m["files"]}
changes=[];skipped=[];checked=0
for name in scopes:
    base=ROOT/name
    assert base.is_dir(),name
    for src in sorted(base.rglob("*")):
        rel=src.relative_to(base)
        if any(x in excluded for x in rel.parts) or src.is_symlink() or not src.is_file(): continue
        special=src.name=="SHA256SUMS" or (name=="pa184-20261127" and src.suffix in {".pdf",".log"} and rel.parts[0].startswith("protocol-a"))
        if src.suffix.lower() not in allowed and not special: continue
        dest="research-notes/"+name+"/"+rel.as_posix()
        if badname.search(str(rel)) or src.stat().st_size>8_000_000: skipped.append({"path":dest,"reason":"excluded filename or size"});continue
        raw=src.read_bytes()
        if secret.search(raw) or re.search(rb"(?m)^\s*\[ordinal [0-9]+|^conversation-[0-9]+\.txt ",raw):raise RuntimeError("Review content before copying: "+dest)
        digest=hashlib.sha256(raw).hexdigest()
        out=REPO/dest
        assert out.resolve().is_relative_to(REPO/"research-notes")
        changed=not out.exists() or hashlib.sha256(out.read_bytes()).hexdigest()!=digest
        if changed:
            out.parent.mkdir(parents=True,exist_ok=True)
            out.write_bytes(raw)
            assert hashlib.sha256(out.read_bytes()).hexdigest()==digest
            changes.append({"path":dest,"bytes":len(raw),"sha256":digest})
        index[dest]={"path":dest,"bytes":len(raw),"sha256":digest}
        checked+=1
# Manifest paths are relative to the PA184 construction directory.
pb=REPO/"research-notes/pa184-20261127"
bound=[]
for line in (pb/"protocol-a-3.0/SHA256SUMS").read_text(encoding="utf-8").splitlines():
    expected,rel=line.split(None,1);f=(pb/rel.strip()).resolve()
    assert f.is_relative_to(pb),rel
    actual=hashlib.sha256(f.read_bytes()).hexdigest()
    assert actual==expected,(rel,actual,expected)
    bound.append(rel.strip())
m["files"]=list(index.values())
m["latest_update"]="2026-11-27 PA184 PRA 3.0 and parallel Q research snapshot; mathematical acceptance is governed by the dated release records."
manifest.write_bytes((json.dumps(m,indent=2)+"\n").encode("utf-8"))
existing_report=REPO/"evidence/pa184-pra-v3.0-snapshot.json"
if existing_report.exists():
 old_changes=json.loads(existing_report.read_text(encoding="utf-8"))["newOrChangedFiles"]
 combined={x["path"]:x for x in old_changes}
 combined.update({x["path"]:x for x in changes})
 changes=list(combined.values())
report={"date":"2026-11-27","scopes":scopes,"comparedSourceFiles":checked,"newOrChangedFiles":changes,"releaseManifestVerifiedEntries":len(bound),"skipped":skipped,"scope":"PA184 PRA paper release; Q research remains without an accepted B-calibrated literal machine. Regenerable page images and build dependencies excluded."}
(REPO/"evidence/pa184-pra-v3.0-snapshot.json").write_text(json.dumps(report,indent=2)+"\n",encoding="utf-8")
p=REPO/"machines/pa184/README.md"
text=p.read_text(encoding="utf-8")
if "## Historical version 1.0" not in text:
    text=text.replace("The [version 1.0 release]","## Historical version 1.0\n\nThe [version 1.0 release]",1)
    p.write_bytes(text.encode("utf-8"))
print(json.dumps({"compared":checked,"newOrChanged":len(changes),"newBytes":sum(x["bytes"] for x in changes),"allManifestFiles":len(index),"releaseManifestEntries":len(bound),"skipped":skipped}))
