"""Check both quotients against every source row in EFA1887's frozen coverage."""
import argparse, hashlib, json, struct
from pathlib import Path
def digest(path): return hashlib.sha256(path.read_bytes()).hexdigest()
def table(path, size):
    rows = []
    for line in path.read_text(encoding="ascii").splitlines():
        q, b, v, d, t = line.split()
        assert (int(q), int(b)) == divmod(len(rows), 2) and v in ('0','1') and d in ('L','R') and 0 <= int(t) <= size
        rows.append((int(v), d, int(t)))
    assert len(rows) == 2*size
    return rows
def check(raw, mask, projection, rows):
    n = len(raw)//2
    halt = len(rows)//2
    assert len(projection)==n and projection[0]==0
    assert {v for v in projection if v!=-1}==set(range(halt))
    for i in range(n):
        assert (projection[i]>=0)==bool(mask[2*i] or mask[2*i+1])
    hits=0
    for i,(active,a) in enumerate(zip(mask,raw,strict=True)):
        if not active: continue
        target = a>>2
        dest = halt if target==n else projection[target]
        assert 0 <= dest <= halt and ((dest==halt)==(target==n))
        assert rows[2*projection[i//2]+i%2]==(a&1, 'R' if a&2 else 'L',dest)
        hits+=1
    return hits
if __name__=='__main__':
    ap=argparse.ArgumentParser()
    for name in ('baseline','raw','candidate','mapping','receipt'): ap.add_argument(name,type=Path)
    a=ap.parse_args()
    maskfile=a.baseline/'independent-mask.bin'
    assert digest(maskfile)=='21f9ff501945233d2dd672d7c9cca3cf65b441a1928cc96a55aa39af875f24df'
    assert maskfile.read_bytes()==(a.baseline/'mask.bin').read_bytes()
    mask=maskfile.read_bytes()
    assert len(mask)==4682 and set(mask)=={0,1}
    raw=[i[0] for i in struct.iter_unpack('<I',a.raw.read_bytes())]
    oldfile=a.baseline/'efa1887.tm'; assert digest(oldfile)=='7811e5ddd9ae66db50d2a7544bcfb77abab0a8d0462a93ae6abb3325622814d4'
    old=json.loads((a.baseline/'map.json').read_text('utf-8-sig'))['map']
    assert check(raw,mask,old,table(oldfile,1887))==3922
    m=json.loads(a.mapping.read_text('utf-8-sig')); size=m['record']
    rows=table(a.candidate,size)
    assert check(raw,mask,m['map'],rows)==3922
    bad=rows.copy(); j=next(i for i,b in enumerate(mask) if b); k=2*m['map'][j//2]+j%2
    v,move,t=bad[k]; bad[k]=(1-v,move,t)
    try: check(raw,mask,m['map'],bad)
    except AssertionError: pass
    else: raise AssertionError('corruption accepted')
    receipt=dict(states=size,raw_states=2341,baseline_states=1887,covered_rows=3922,candidate_sha256=digest(a.candidate),map_sha256=digest(a.mapping),raw_le32_sha256=digest(a.raw),mask_sha256=digest(maskfile),start_and_halt_verified=True,flipped_write_rejected=True)
    a.receipt.write_text(json.dumps(receipt,indent=2)+'\n')
    print(json.dumps(receipt))

