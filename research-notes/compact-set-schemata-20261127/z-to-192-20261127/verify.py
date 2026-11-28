"""Check the released raw machine against both literal TM tables."""
from pathlib import Path
import hashlib,json

HERE=Path(__file__).resolve().parent
BASE=HERE.parent/"z1618-20261127"
def digest(x):
    return hashlib.sha256(x).hexdigest()

def check(file, mapping, raw, mask):
    lines=file.read_text().splitlines()
    n=len(lines)//2
    assert len(lines)==2*n and mapping[0]==0
    parsed=[]
    for i,line in enumerate(lines):
        q,b,w,d,p=line.split()
        assert (int(q),int(b))==divmod(i,2)
        assert w in ('0','1') and d in ('L','R') and 0<=int(p)<=n
        parsed.append((int(w),d,int(p)))
    used=set()
    for i,(a,allowed) in enumerate(zip(raw,mask,strict=True)):
        if not allowed:continue
        q,b=divmod(i,2)
        src=mapping[q]
        dest=a//4
        target=n if dest==len(mapping) else mapping[dest]
        assert 0<=src<n and 0<=target<=n
        assert parsed[2*src+b]==(a&1,'R' if a&2 else 'L',target)
        used.add(src)
    assert len(used)==n
    return n

if __name__=='__main__':
    raw=json.loads((HERE/'raw.json').read_text())
    mask=(BASE/'mask.bin').read_bytes()
    assert mask==(BASE/'independent-mask.bin').read_bytes()
    assert digest(mask)==json.loads((BASE/'build-receipt.json').read_text())['maskHash']
    assert digest((BASE/'z1618.tm').read_bytes())=='2938c8f1e30e95920f6846ec3988cdbd386d1e4a47c9a417e3ea81462975ea17'
    old=json.loads((BASE/'map.json').read_text())['map']
    oldsize=check(BASE/'z1618.tm',old,raw,mask)
    win=json.loads((HERE/'winner.json').read_text())
    size=check(HERE/'winner.tm',win['map'],raw,mask)
    assert size==win['size'] and win['sha256']==digest((HERE/'winner.tm').read_bytes())
    print(json.dumps(dict(baseline=oldsize,winner=size,workingRows=2*size,checkedRawRows=sum(mask),maskSHA256=digest(mask),tableSHA256=win['sha256'])))
