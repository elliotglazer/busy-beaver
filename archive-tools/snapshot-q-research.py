from pathlib import Path
import hashlib,json,re
REPO=Path(__file__).resolve().parents[1]
ROOT=REPO.parent
SCOPES=["q183-20261127","q218-baseline-20261127","q218-review-20261127","q218-blocks-20261127","q218-interface-20261127"]
ALLOWED={".md",".txt",".py",".js",".cjs",".mjs",".json",".tm",".lean",".qil",".qilb",".csv",".tsv",".toml"}
EXCLUDED={".git",".lake","__pycache__","node_modules","vendor","packages","reference","baseline",".aws",".codex",".agents"}
BADNAME=re.compile(r"transcript|conversation|chatlog|rollout|commentary|credentials|secrets|api[-_]?keys|access[-_]?tokens",re.I)
SECRET=re.compile(rb"(?<![A-Za-z0-9])(?:github_pat_[A-Za-z0-9_]{30,}|gh[pousr]_[A-Za-z0-9]{30,}|AKIA[A-Z0-9]{16}|sk-proj-[A-Za-z0-9_-]{25,})")
def digest(b): return hashlib.sha256(b).hexdigest()
mp=REPO/"evidence/local-archive-manifest.json"
manifest=json.loads(mp.read_text(encoding="utf-8-sig"))
index={x["path"]:x for x in manifest["files"]}
changes=[];checked=0;skipped=[]
source_review=ROOT/"q218-review-20261127"
source_manifest=json.loads((source_review/"MANIFEST-v6.json").read_text(encoding="utf-8"))

extra_names=["CLAUSE-REVIEW-SNAPSHOT.json","SHALLOW-REVIEW-SNAPSHOT.json","CALIBRATION-PRINCIPAL-SNAPSHOT.json","MODAL-UNPAID-SNAPSHOT.json","ANY-MACHINE-REVIEW-SNAPSHOT.json","CANTOR-MODEL-REVIEW-SNAPSHOT.json","CANTOR-PAPER-SNAPSHOT.json","LAZY-MODAL-REVIEW-SNAPSHOT.json","HISTORY-AND-CONVERSION-SNAPSHOT.json","CONDITIONAL-CONSTRUCTION-REVIEW-SNAPSHOT.json","GAMMA-BETA-REVIEW-SNAPSHOT.json","MACHINE-NOTIONS-REVIEW-SNAPSHOT.json","Q105611-REVIEW-SNAPSHOT.json"]
extra_reviews=[]
for name in extra_names:
    packet=json.loads((source_review/name).read_text(encoding="utf-8"))
    base=ROOT if packet.get("path_base")=="parent of q218-review-20261127" or name in {"CALIBRATION-PRINCIPAL-SNAPSHOT.json","MODAL-UNPAID-SNAPSHOT.json","ANY-MACHINE-REVIEW-SNAPSHOT.json","CANTOR-MODEL-REVIEW-SNAPSHOT.json","CANTOR-PAPER-SNAPSHOT.json","LAZY-MODAL-REVIEW-SNAPSHOT.json","HISTORY-AND-CONVERSION-SNAPSHOT.json","CONDITIONAL-CONSTRUCTION-REVIEW-SNAPSHOT.json","GAMMA-BETA-REVIEW-SNAPSHOT.json","MACHINE-NOTIONS-REVIEW-SNAPSHOT.json","Q105611-REVIEW-SNAPSHOT.json"} else source_review
    entries=packet.get("files",packet.get("entries"))
    assert entries, "empty supplemental review: "+name
    for item in entries:
        rel=item.get("path",item.get("file"))
        raw=(base/rel).read_bytes()
        assert len(raw)==item["bytes"] and digest(raw)==item["sha256"],"supplemental source pin: "+rel
    extra_reviews.append({"path":"research-notes/q218-review-20261127/"+name,
        "sha256":digest((source_review/name).read_bytes()),"files":len(entries)})

for item in source_manifest["files"]:
    raw=(source_review/item["path"]).read_bytes()
    assert len(raw)==item["bytes"] and digest(raw)==item["sha256"],"source pin: "+item["path"]
assert digest((source_review/source_manifest["previous_manifest"]).read_bytes())==source_manifest["previous_manifest_sha256"]
for scope in SCOPES:
    srcbase=ROOT/scope
    for src in sorted(srcbase.rglob("*")):
        rel=src.relative_to(srcbase)
        if any(p in EXCLUDED for p in rel.parts) or src.is_symlink() or not src.is_file(): continue
        if src.suffix.lower() not in ALLOWED: continue
        if BADNAME.search(str(rel)) or src.stat().st_size>8_000_000:
            skipped.append(str(rel)); continue
        raw=src.read_bytes()
        if raw!=src.read_bytes(): raise RuntimeError("source changed during read: "+str(src))
        if SECRET.search(raw) or re.search(rb"(?m)^\s*\[ordinal [0-9]+|^conversation-[0-9]+\.txt ",raw):
            raise RuntimeError("review source before copying: "+str(src))
        path="research-notes/"+scope+"/"+rel.as_posix()
        dst=REPO/path
        assert dst.resolve().is_relative_to(REPO/"research-notes")
        entry={"path":path,"bytes":len(raw),"sha256":digest(raw)}
        if not dst.exists() or digest(dst.read_bytes())!=entry["sha256"]:
            dst.parent.mkdir(parents=True,exist_ok=True);dst.write_bytes(raw)
            assert digest(dst.read_bytes())==entry["sha256"]
        if index.get(path)!=entry: changes.append(entry)
        index[path]=entry;checked+=1
# Exact raw binary backend dependencies of Q105611, not additional EFA research.
for rel in ["efa1988-20261127/backend/research/header.mjs","efa1988-20261127/backend/stored.mjs","efa1988-20261127/backend/table.mjs","efa1988-20261127/backend/check-core.mjs"]:
    raw=(ROOT/rel).read_bytes()
    assert not SECRET.search(raw),rel
    path="research-notes/"+rel
    dst=REPO/path
    dst.parent.mkdir(parents=True,exist_ok=True);dst.write_bytes(raw)
    entry={"path":path,"bytes":len(raw),"sha256":digest(raw)}
    if index.get(path)!=entry:changes.append(entry)
    index[path]=entry;checked+=1
# Check the frozen review content and source pins, without rewriting its manifest.
review=REPO/"research-notes/q218-review-20261127"
rm=json.loads((review/"MANIFEST-v6.json").read_text(encoding="utf-8"))
for item in rm["files"]:
    raw=(review/item["path"]).read_bytes()
    assert len(raw)==item["bytes"] and digest(raw)==item["sha256"],item["path"]
assert digest((review/rm["previous_manifest"]).read_bytes())==rm["previous_manifest_sha256"]
baseline=REPO/"research-notes/q218-baseline-20261127"
for name,sha in {
 "BOUNDED-FORWARD-SCHEDULER-v2.md":"fbd3b4d3bbd3f44cd565e8d32e38de54a05edf13d642e4a905028c374973afa7",
 "PROBE-LABEL-BOUND.md":"a82de28b235496caf1863bd0fe875cf1b3273e38982f289bafd5338a546bfcdb",
 "CURRENT-RESULT.md":"982760a6443db84f1377cfba7741a5cc40afc73c4b8d5a6311c31a311c859896"}.items():
    assert digest((baseline/name).read_bytes())==sha,name
manifest["files"]=list(index.values())
manifest["latest_update"]="2026-11-27 Q105611 ordinary consistency / segmented-history paper theorem and reviewed source artifacts; B full-history calibration remains open."
mp.write_bytes((json.dumps(manifest,indent=2)+"\n").encode("utf-8"))
report_path=REPO/"evidence/q-b-calculus-20261127-snapshot.json"
if report_path.exists():
    prior=json.loads(report_path.read_text(encoding="utf-8"))
    cumulative={x["path"]:x for x in prior["newOrChangedFiles"]}
    cumulative.update({x["path"]:x for x in changes})
    changes=list(cumulative.values())
report={"date":"2026-11-27","type":"additive research snapshot accompanying the Q105611 segmented-history result",
 "scopes":SCOPES,"comparedSourceFiles":checked,"newOrChangedFiles":changes,
 "reviewManifest":"research-notes/q218-review-20261127/MANIFEST-v6.json",
 "reviewManifestSha256":digest((review/"MANIFEST-v6.json").read_bytes()),
 "verifiedReviewContentFiles":len(rm["files"]),"supplementalReviews":extra_reviews,"allManifestFiles":len(index),
 "skipped":skipped,
 "status":"Independent paper review accepts ordinary Con_Ggamma(Q) iff absence of generic segmented-circuit halting diagrams for the concrete 105611-state table. The full explicit-history theorem over B remains open. Earlier Q218 and conditional calculus notes retain their own qualifications; exploratory files outside frozen reviewed sets are not accepted merely by inclusion."}
(REPO/"evidence/q-b-calculus-20261127-snapshot.json").write_bytes((json.dumps(report,indent=2)+"\n").encode("utf-8"))
print(json.dumps({"compared":checked,"changed":len(changes),"bytes":sum(x["bytes"] for x in changes),
 "manifestTotal":len(index),"reviewEntries":len(rm["files"]),"skipped":skipped}))
