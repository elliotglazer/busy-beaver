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
print(len(files), "files verified", flush=True)
for args in (["blank.py"], ['verify.py', '--mutate']):
    output = subprocess.check_output([sys.executable, "-B", *args], cwd=here)
    print(output.decode().rstrip(), flush=True)
    if "--mutate" in args:
        # Python writes CRLF on Windows. The archived transcript uses LF.
        assert output.replace(b"\r\n", b"\n") == (here / "expected.txt").read_bytes()
print("Finite checks passed. Written proof obligations remain.")
