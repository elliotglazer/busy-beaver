import hashlib,sys
from pathlib import Path

def check(raw,k):
    rows = [line.split() for line in raw.decode("ascii").splitlines()
            if line.strip() and not line.startswith("#")]
    table = {}
    for i,fields in enumerate(rows):
        if len(fields)==2:
            for r,move in enumerate(fields):
                assert (i,r) not in table
                table[i,r] = (1,"R",k) if move=="---" else (int(move[0]),move[1],int(move[2:]))
        else:
            q,r,w,d,u = fields
            index = int(q),int(r)
            assert index not in table
            table[index] = int(w),d,int(u)
    assert set(table)=={(q,r) for q in range(k) for r in (0,1)}
    assert all(w in (0,1) and d in ("L","R") and 0<=u<=k for w,d,u in table.values())
    halts = sum(u==k for w,d,u in table.values())
    assert halts>0
    if k == 181:
        assert all(u != 0 for w,d,u in table.values())
        assert {index for index,(_,_,u) in table.items() if u == k} == {(0,1),(49,0)}
    steps = {170:64169,181:11137,276:106890,287:71879,336:71879,339:71839,469:39753}.get(k,10000)
    marks = set()
    head = state = 0
    for _ in range(steps):
        w,d,state = table[state,int(head in marks)]
        assert state!=k
        (marks.add if w else marks.discard)(head)
        head += 1 if d=="R" else -1
    digest = hashlib.sha256(raw.replace(b"\r\n",b"\n").rstrip(b"\n")+b"\n").hexdigest()
    return f"| {k} | {digest} | {halts} | {steps} | {state} | {head} | {len(marks)} |"

if __name__ == "__main__":
    if not __debug__:
        sys.exit('Run without -O')
    print(check(Path(sys.argv[2]).read_bytes(),int(sys.argv[1])))
