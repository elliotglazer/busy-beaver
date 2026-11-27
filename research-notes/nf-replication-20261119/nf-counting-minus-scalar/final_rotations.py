import json,hashlib
from pathlib import Path
out=Path(__file__).resolve().parent
exec((out/"rotation_geometry.py").read_text().split("ok=[]")[0])
first=json.loads((out/"ordinary-rotations-geometry.json").read_bytes())["valid"]
extra=json.loads((out/"ordinary-safe-extra.json").read_bytes())["results"]
dedup={}
for hist,n,t in first+extra:
 def path(s):
  for p,d in hist:s=act(s,p,d)
  return s
 paths=[path(r[0]) for r in rows]
 assert all("000000" not in s and not (r[1]=="CI" and s.endswith("00000")) for s,r in zip(paths,rows))
 digest=hashlib.sha256(" ".join(paths).encode()).hexdigest()
 dedup[digest]=min(t,dedup.get(digest,999))
res={"geometry_eligible_unique":len(dedup),"first_eligible":len(first),"additional_priced":len(extra),"best":min(dedup.values()),"distribution":{str(n):list(dedup.values()).count(n) for n in sorted(set(dedup.values()))}}
print(res);(out/"rotation-summary.json").write_text(json.dumps(res,indent=2))
