"""Check file coverage and run two different finite tests. No downloads."""
from pathlib import Path
import hashlib
import subprocess
import sys

if not __debug__:
    raise SystemExit("Enable assertions")
here = Path(__file__).resolve().parent
files = set()
for line in (here / "SHA256SUMS").read_text().splitlines():
    digest, name = line.split("  ", 1)
    path = here / name
    assert path.resolve().is_relative_to(here) and name not in files
    assert hashlib.sha256(path.read_bytes()).hexdigest() == digest, name
    files.add(name)
assert files == {p.relative_to(here).as_posix() for p in here.rglob("*")
                 if p.is_file() and p != here / "SHA256SUMS" and "__pycache__" not in p.parts}
inventory = (here / "source-map.tsv").read_text().splitlines()[1:]
assert len(inventory) == len({line.split("\t")[0] for line in inventory}) == 257
for line in inventory:
    name, original, edition, comparison, proposal = line.split("\t")
    assert "predecessor/" + name in files
    assert hashlib.sha256((here / "predecessor" / name).read_bytes()).hexdigest() == proposal
print(len(files), "files verified", flush=True)
for args in (["blank.py"], ['verify.py']):
    output = subprocess.check_output([sys.executable, "-B", *args], cwd=here)
    print(output.decode().rstrip(), flush=True)
    if "--mutate" in args:
        assert output == (here / "expected.txt").read_bytes()
print("Finite checks passed. Written proof obligations remain.")
