from pathlib import Path
import json, hashlib
from reduce import quotient, window_masks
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
semanticMask=mask.copy()
windowMask=window_masks(rows,4)
mask=[a & b for a,b in zip(mask,windowMask)]
print('locally eliminated',sum((a^b).bit_count() for a,b in zip(mask,semanticMask)),flush=True)
best=start+1
scores=[]
for seed in range(3):
    out,image=quotient(rows,mask,seed)
    size=len(out);scores.append(size)
    if size>=best:continue
    best=size
    final=[image[i] if i>=0 and image[i] is not None else -1 for i in mapping]
    payload=''.join(f'{q} {b} {w} {d} {p if p>=0 else size}\n' for q,row in enumerate(out) for b,(w,d,p) in enumerate(row)).encode()
    path=here/'guarded.tm'
    path.write_bytes(payload)
    guarded=bytes(int(bool(flag and windowMask[mapping[i//2]] & (1<<(i%2)))) for i,flag in enumerate(allowed))
    assert check(path,final,raw,guarded)==size
    (here/'guarded-mask.bin').write_bytes(guarded)
    (here/'guarded.json').write_text(json.dumps(dict(size=size,seed=seed,start=start,raw=len(raw)//2,sha256=hashlib.sha256(payload).hexdigest(),map=final)))
print(json.dumps(dict(baseline=start,best=best,scores=scores)))
(here/'guarded-results.json').write_text(json.dumps(dict(baseline=start,best=best,scores=scores)))

