from pathlib import Path
import json,hashlib,shutil,datetime
root=Path(r"C:\Users\glaze\.codex\visualizations\2026\10\17\01a14846-7b43-7992-86f1-860f7b735194")
repo=root/"busy-beaver-release"
def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()
def write(p,s): p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(s.encode("utf-8"))
entries=[]
def cp(src,dst,h=None):
    if h: assert sha(src)==h,(src,sha(src),h)
    dst.parent.mkdir(parents=True,exist_ok=True)
    shutil.copyfile(src,dst)
    assert sha(dst)==sha(src)
    entries.append({"path":dst.relative_to(repo).as_posix(),"bytes":dst.stat().st_size,"sha256":sha(dst)})
pra=root/"pra-champion-20261127"
manifest=json.loads((pra/"MANIFEST.json").read_text())
assert sha(pra/"MANIFEST.json")=="e0451d06b2a0534d264a74a3680e4718302520096cb525ddf20fb805db83d4ae"
for rel,info in manifest["files"].items(): cp(pra/rel,repo/"machines/pra10832"/rel,info["sha256"])
cp(pra/"MANIFEST.json",repo/"machines/pra10832/MANIFEST.json")
z=root/"z-champion-20261127"
assert sha(z/"SHA256SUMS.txt")=="75a28ded09ba81434c9d562f0b6d2664b2d24ed36eeb36255670e9b6713e3b54"
for line in (z/"SHA256SUMS.txt").read_text().splitlines():
    h,rel=line.split("  ",1);cp(z/rel,repo/"machines/z9677"/rel,h)
cp(z/"SHA256SUMS.txt",repo/"machines/z9677/SHA256SUMS.txt")
review=root/"direct-theory-review-20261127"
report={"scope":"Independent final artifact binding and PDF review, supplementing ROOT-MATH-COMPOSITION-REVIEW-v2.md",
"date":"2026-11-27","PRA10832":{"table":manifest["table_sha256"],"tex":manifest["tex_sha256"],"pdf":manifest["pdf_sha256"],
"pdf_review":"All 13 original pages visually reviewed. The final bookmarked PDF has unchanged TeX; agent's pinned pdf-qa.json reports all 13 rasters pixel-identical. Independently reproduced table and compiler mutation controls are recorded in this directory."},
"Z9677":{"table":sha(z/"z9677.tm"),"tex":sha(z/"z9677.tex"),"pdf":sha(z/"z9677.pdf"),
"pdf_review":"Root rendered and visually inspected all nine final pages at scale-to1000; text, clauses and tables are readable, with no clipping or missing glyphs. Full standalone TeX read and compared with accepted PROOF.md."},
"limitations":"Paper arguments and ordinary software checks. No Lean certification or minimality claim. Historical PRA243, EFA303 and Q218 are not upgraded."}
write(review/"FINAL-ARTIFACT-REVIEW-v3.json",json.dumps(report,indent=2)+"\n")
for p in review.iterdir():
    if p.is_file():cp(p,repo/"evidence/direct-theory-review-20261127"/p.name)
for folder in ["pra-rom-reproduction","z-reproduction","efa-rom-reproduction","pra-rom-controls-v2","z-controls-v2"]:
    for p in (review/folder).iterdir():
        if p.is_file() and p.suffix in [".json",".mjs"]:
            cp(p,repo/"evidence/direct-theory-review-20261127"/folder/p.name)
write(repo/"evidence/direct-baseline-import.json",json.dumps({"date":"2026-11-27","files":entries},indent=2)+"\n")
print(json.dumps({"files":len(entries),"bytes":sum(e["bytes"] for e in entries),"PRA_manifest":sha(pra/"MANIFEST.json"),"Z_manifest":sha(z/"SHA256SUMS.txt")}))
