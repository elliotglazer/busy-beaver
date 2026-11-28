"""Replay the archived SEFA308 evidence in a temporary directory."""
from hashlib import sha256
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[1]
LANES = REPO / "research-notes/k215-optimization/lanes"

def read(path):
    return json.loads(path.read_bytes())

def run(work, script, *args, negative=False):
    result = subprocess.run([sys.executable, "-B", str(script), *map(str, args)],
                            cwd=work, text=True, capture_output=True)
    if negative:
        if result.returncode == 0 or "literal transition mismatch" not in result.stderr:
            raise RuntimeError("corrupt initial write escaped rejection")
    elif result.returncode:
        raise RuntimeError(result.stdout + result.stderr)

for line in (HERE / "SHA256SUMS.txt").read_text().splitlines():
    digest, name = line.split("  ", 1)
    assert sha256((HERE / name).read_bytes()).hexdigest() == digest, name

with tempfile.TemporaryDirectory() as tmp:
    work = Path(tmp) / "sefa308"
    shutil.copytree(HERE, work)
    run(work, REPO / "machines/sefa360/check-source.py", LANES, LANES / "efa-lean")
    assert read(work / "source-audit.json") == read(HERE / "source-audit.json")
    run(work, work / "verify.py", work, LANES)
    assert read(work / "verified.json") == read(HERE / "verified.json")
    run(work, work / "check-affine.py", LANES)
    assert (work / "dispatch-durations.json").read_bytes() == (HERE / "dispatch-durations.json").read_bytes()
    run(work, work / "lower_bound.py", work)
    assert read(work / "lower-bound.json") == read(HERE / "lower-bound.json")
    run(work, work / "verify.py", work, LANES, "--corrupt", negative=True)
    print("SEFA308 passed source audit, blank startup, 8,804 symbolic cases and clocks, quotient bound, and corruption control.")
