"""Independent literal-table structure check; no compiler imports."""
from pathlib import Path
import hashlib,json
ROOT=Path(__file__).resolve().parents[1]
HERE=Path(__file__).resolve().parent
def parse(raw):
    rows={}
    for line in raw.decode("ascii").splitlines():
        parts=line.split()
        if len(parts)!=5: raise ValueError("five columns required")
        q,b,w,d,t=parts
        q,b,w,t=map(int,(q,b,w,t))
        if q<0 or b not in (0,1) or w not in (0,1) or d not in ("L","R"):
            raise ValueError("invalid state, bit or direction")
        if (q,b) in rows: raise ValueError("duplicate row")
        rows[q,b]=(w,d,t)
    n=len(rows)//2
    if len(rows)!=2*n or set(rows)!={(q,b) for q in range(n) for b in (0,1)}:
        raise ValueError("incomplete dense working states")
    if not all(0<=t<=n for _,_,t in rows.values()):
        raise ValueError("target outside working states and unique halt")
    if not any(t==n for _,_,t in rows.values()):
        raise ValueError("no transition to designated halt")
    seen={0};queue=[0]
    for q in queue:
        for b in (0,1):
            t=rows[q,b][2]
            if t!=n and t not in seen: seen.add(t);queue.append(t)
    if len(seen)!=n: raise ValueError("graph-unreachable working state")
    return dict(working_states=n,rows=2*n,halt_state=n,graph_reachable=len(seen),
                halt_rows=sum(t==n for _,_,t in rows.values()))
def negative_tests(raw):
    lines=raw.splitlines()
    cases=[b"\n".join(lines[:-1])+b"\n",raw+lines[0]+b"\n"]
    for col,value in ((2,b"2"),(3,b"S"),(4,b"9999999999")):
        parts=lines[0].split();parts[col]=value
        cases.append(b" ".join(parts)+b"\n"+b"\n".join(lines[1:])+b"\n")
    for bad in cases:
        try: parse(bad)
        except ValueError: pass
        else: raise AssertionError("malformed table accepted")
    return len(cases)
specs=[
("efa-champion-20261127/rom/ordinary-rom.tm",9840,"73badcc9e8093869eaa094af2d407bf9d4bc72a5876e8ff3f9f2ba97522d8f47"),
("z-champion-20261127/z9677.tm",9677,"022b88b33f6b0020f0d42e1a325cb58b5792dadd03015f3efab30a676ffdb7dd"),
("pra-champion-20261127/rom/ordinary-rom.tm",10832,"72896f59552bebbab3c4cd90fa29486cc29a1bf53bb88d8ab81f5982bf65a95f")]
report={"date":"2026-11-27","checker":"root, independently written Python; no generator imports",
        "scope":"literal state counts, row completeness, graph reachability, halt convention, source hashes; no mathematical calibration claim","tables":[]}
for path,n,digest in specs:
    raw=(ROOT/path).read_bytes()
    actual=hashlib.sha256(raw).hexdigest()
    assert actual==digest,path
    result=parse(raw)
    assert result["working_states"]==n,path
    report["tables"].append(dict(path=path,bytes=len(raw),sha256=actual,
        rejected_malformed_cases=negative_tests(raw),**result))
(HERE/"literal-table-review-v2.json").write_bytes((json.dumps(report,indent=2)+"\n").encode("utf-8"))
print(json.dumps(report,indent=2))
