from pathlib import Path
import hashlib,json,subprocess
REPO=Path(__file__).resolve().parents[1]
def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()
snapshot=json.loads((REPO/"evidence/q-b-calculus-20261127-snapshot.json").read_text(encoding="utf-8"))
index={x["path"]:x for x in json.loads((REPO/"evidence/local-archive-manifest.json").read_text(encoding="utf-8"))["files"]}
for x in snapshot["newOrChangedFiles"]:
    p=REPO/x["path"]
    assert index[x["path"]]==x
    assert p.stat().st_size==x["bytes"] and sha(p)==x["sha256"],x["path"]
review=REPO/snapshot["reviewManifest"]
assert sha(review)==snapshot["reviewManifestSha256"]
r=json.loads(review.read_text(encoding="utf-8"))
for x in r["files"]:
    p=review.parent/x["path"]
    assert p.stat().st_size==x["bytes"] and sha(p)==x["sha256"],x["path"]
assert sha(review.parent/r["previous_manifest"])==r["previous_manifest_sha256"]

for item in snapshot.get("supplementalReviews",[]):
    path=REPO/item["path"]
    assert sha(path)==item["sha256"]
    packet=json.loads(path.read_text(encoding="utf-8"))
    base=REPO/"research-notes" if packet.get("path_base")=="parent of q218-review-20261127" or path.name in {"CALIBRATION-PRINCIPAL-SNAPSHOT.json","MODAL-UNPAID-SNAPSHOT.json","ANY-MACHINE-REVIEW-SNAPSHOT.json","CANTOR-MODEL-REVIEW-SNAPSHOT.json","CANTOR-PAPER-SNAPSHOT.json","LAZY-MODAL-REVIEW-SNAPSHOT.json","HISTORY-AND-CONVERSION-SNAPSHOT.json","CONDITIONAL-CONSTRUCTION-REVIEW-SNAPSHOT.json","GAMMA-BETA-REVIEW-SNAPSHOT.json","MACHINE-NOTIONS-REVIEW-SNAPSHOT.json","Q105611-REVIEW-SNAPSHOT.json"} else path.parent
    entries=packet.get("files",packet.get("entries"))
    assert entries, "empty supplemental review: "+str(path)
    for row in entries:
        rel=row.get("path",row.get("file"))
        p=REPO/rel[len("busy-beaver-release/"):] if rel.startswith("busy-beaver-release/") else base/rel
        assert p.stat().st_size==row["bytes"] and sha(p)==row["sha256"],rel

checks=json.loads((REPO/"evidence/q-b-calculus-20261127-checks.json").read_text(encoding="utf-8"))
assert all(x["exit_code"]==0 for x in checks["checks"])
print(json.dumps({"archiveEntriesVerified":len(snapshot["newOrChangedFiles"]),"frozenReviewEntriesVerified":len(r["files"]),"recordedSuccessfulCommands":len(checks["checks"]),"status":"PASS"}))
