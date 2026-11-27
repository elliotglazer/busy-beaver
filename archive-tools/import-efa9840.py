from pathlib import Path
import json,hashlib,shutil
root=Path(r"C:\Users\glaze\.codex\visualizations\2026\10\17\01a14846-7b43-7992-86f1-860f7b735194")
repo=root/"busy-beaver-release"
src=root/"efa-champion-20261127"
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
assert sha(src/"SHA256SUMS.json")=="b2940d750695269fd99f0892c2b67b27cf30eb16e12ef6bf5391190c0f857bf4"
m=json.loads((src/"SHA256SUMS.json").read_text(encoding="utf-8"))
for rel,item in m["files"].items():
    assert sha(src/rel)==item["sha256"],rel
    dst=repo/"machines/efa9840"/rel;dst.parent.mkdir(parents=True,exist_ok=True)
    shutil.copyfile(src/rel,dst)
    assert sha(dst)==item["sha256"]
shutil.copyfile(src/"SHA256SUMS.json",repo/"machines/efa9840/SHA256SUMS.json")
print(json.dumps({"copied_files":len(m["files"]),"manifest":sha(src/"SHA256SUMS.json")}))
