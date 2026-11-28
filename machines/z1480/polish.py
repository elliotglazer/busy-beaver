from pathlib import Path
import json, hashlib
from reduce import quotient
from verify import check

here=Path(__file__).resolve().parent
meta=json.loads((here/'fused-hill.json').read_text())
raw=json.loads((here/'fused-raw.json').read_text())
allowed=(here/'fused-mask.bin').read_bytes()
start=meta['size']
mapping=meta['map']
original=(here/'fused-hill.tm').read_bytes()
assert hashlib.sha256(original).hexdigest()==meta['sha256']
assert check(here/'fused-hill.tm',mapping,raw,allowed)==start
rows=[[] for _ in range(start)]
mask=[0]*start
for line in original.decode().splitlines():
    q,b,w,d,p=line.split()
    rows[int(q)].append((int(w),d,int(p) if int(p)<start else -1))
for i,v in enumerate(allowed):
    if v:mask[mapping[i//2]]|=1<<(i%2)
best=start+1
scores=[]
for seed in range(12):
    out,image=quotient(rows,mask,seed)
    size=len(out);scores.append(size)
    if size>=best:continue
    best=size
    final=[image[i] if i>=0 else -1 for i in mapping]
    payload=''.join(f'{q} {b} {w} {d} {p if p>=0 else size}\n' for q,row in enumerate(out) for b,(w,d,p) in enumerate(row)).encode()
    path=here/'polished.tm'
    path.write_bytes(payload)
    assert check(path,final,raw,allowed)==size
    (here/'polished.json').write_text(json.dumps(dict(size=size,seed=seed,start=start,raw=len(raw)//2,sha256=hashlib.sha256(payload).hexdigest(),map=final)))
print(json.dumps(dict(baseline=start,best=best,scores=scores)))
(here/'polish-results.json').write_text(json.dumps(dict(baseline=start,best=best,scores=scores)))
