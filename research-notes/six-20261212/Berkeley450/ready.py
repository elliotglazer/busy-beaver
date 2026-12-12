"""Check that each supplied native variant reaches the full permanent frame.
Usage: python -B ready.py old-451.tm machine1.tm ... 
The old table includes the #! start 0 line and the pinned SHA-256 below.
"""
from hashlib import sha256
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError("Keep assertions enabled.")

def read(path):
    data = path.read_bytes()
    rows = []
    for line in data.decode("ascii").splitlines():
        if line == "#! start 0":
            assert not rows
            continue
        q, b, w, d, t = line.split()
        assert (int(q), int(b)) == divmod(len(rows), 2)
        assert w in ("0","1") and d in ("L","R")
        rows.append((int(w), d == "R", int(t)))
    assert len(rows) % 2 == 0 and max(t for _,_,t in rows) == len(rows) // 2
    return rows, sha256(data).hexdigest()

def frame(word, slot, live):
    blocks = [0]*132 + [1] + [0]*59 + live
    bits = word.ljust(slot,"0") + "".join("1"*(r+1)+"0" for r in blocks)
    return 1, int(bits[::-1],2)

def trace(t):
    left = right = q = head = 0
    root = None
    for tick in range(2_000_000):
        if tick == 39753:
            root = q
            assert (left,right) == frame("",19,[0]*9)
        if root == q:
            yield head,left,right,tick,root
        w,advance,q = t[2*q+(right&1)]
        right = (right & ~1) | w
        if advance:
            head += 1
            left, right = 2*left + w, right >> 1
        else:
            head -= 1
            left, right = left >> 1, 2*right + (left&1)
    raise RuntimeError("Missing startup frame")

def check(path, reference=None):
    t, digest = read(path)
    if reference is None:
        assert digest == "034c26fb655f32123c516bfab93be38d5e055415058eb29e856c4c9a80e74d64"
    it = trace(t)
    scans = [next(it) for _ in range(774)]
    if reference is not None:
        assert all(a[:3] == b[:3] for a,b in zip(scans,reference,strict=True))
    else:
        assert scans[-1][3:] == (755805,7)
    assert scans[-1][1:3] == frame("11110001011",107,[0,0,0,0,1,0,0,0,3])
    print(len(t)//2, digest, "startup", scans[-1][3], "dispatcher", scans[-1][4], "verified")
    return scans

if __name__ == "__main__":
    ref = check(Path(sys.argv[1]))
    for name in sys.argv[2:]:
        check(Path(name),ref)
