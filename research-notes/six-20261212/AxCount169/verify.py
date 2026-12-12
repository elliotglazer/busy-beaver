"""Replay with python -B verify.py /path/to/NF_AxCount_170_Verification_2026-12-02.zip.

Uses standard Python 3.10 or later. No archive code runs.
"""
import json
from pathlib import Path
import subprocess
import sys

from source_binding import ARCHIVE, HERE, ZIP_HASH, reference, check_source

if not __debug__:
    raise RuntimeError("Run with checks enabled.")


def reconstruct(data):
    table = {}
    for line in data.decode("ascii").splitlines():
        q, b, w, direction, r = line.split()
        q, b, w, r = map(int, (q,b,w,r))
        assert direction in ("L","R") and w in (0,1) and 0 <= r <= 170
        assert b in (0,1) and 0 <= q < 170 and 2*q+b not in table
        table[2*q+b] = 4*r + 2*w + (direction == "R")
    assert len(table) == 340
    edits = json.loads((HERE/"edits.json").read_bytes())
    assert len(edits) == 25
    for k,v in edits.items():
        u = int(k)
        assert 121 <= u//2 <= 135 and 0 <= v < 680 and v != table[u]
        table[u] = v
    seen, todo = set(), [0]
    while todo:
        q = todo.pop()
        if q != 170 and q not in seen:
            seen.add(q)
            todo.extend(table[2*q+b]//4 for b in (0,1))
    assert set(range(170))-seen == {120}
    rename = {q:i for i,q in enumerate(sorted(seen)+[170])}
    output = []
    for q in sorted(seen):
        for b in (0,1):
            v = table[2*q+b]
            move = "R" if v%2 else "L"
            output.append(f"{rename[q]} {b} {v//2%2} {move} {rename[v//4]}\n")
    assert "".join(output).encode("ascii") == (HERE/"machine.tm").read_bytes()


def verify(path):
    parent, context, original = reference(path)
    reconstruct(parent)
    _, source_checks = check_source(context, original)
    run = subprocess.run([sys.executable, "-B", str(HERE/"audit169.py")],
                         stdout=subprocess.PIPE, check=True)
    report = json.loads(run.stdout)
    assert report == json.loads((HERE/"audit169.json").read_bytes())
    assert report["source_sha256"] == source_checks["source_sha256"]
    assert report["arithmetic_vertices"] == source_checks["arithmetic_vertices"]
    step = subprocess.run([sys.executable, "-B", str(HERE/"logic_check.py"),
                           str(HERE/"source.sites.json")],
                          stdout=subprocess.PIPE, check=True)
    raw_readback = json.loads(step.stdout)
    assert raw_readback["source_sha256"] == source_checks["source_sha256"]
    assert raw_readback["guard"] == source_checks["new_guard"]
    return {"status":"PASS", "archive_sha256":ZIP_HASH, "source":source_checks,
            "raw_readback":raw_readback,
            "machine_sha256":report["machine_sha256"], "physical_replay":"audit169.json"}


if __name__ == "__main__":
    result = verify(Path(sys.argv[1]) if len(sys.argv) > 1 else Path(ARCHIVE))
    receipt = HERE/"verified.json"
    if receipt.exists():
        assert result == json.loads(receipt.read_bytes())
    print(json.dumps(result, indent=2))
