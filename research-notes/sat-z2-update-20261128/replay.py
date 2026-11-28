"""Replay the 245-state table with the enclosed standard-library verifier."""
from pathlib import Path
from tempfile import TemporaryDirectory
from zipfile import ZipFile
import hashlib
import json
import os
import subprocess
import sys

here = Path(__file__).resolve().parent
archive = here / "Z2-245-replay.zip"
machine = "g27-l48000000-245.tm"
receipt = "g27-l48000000-245-verified.json"

def digest(data):
    return hashlib.sha256(data).hexdigest()

assert digest(archive.read_bytes()) == "4c5ec618fe0c4098df8726b9fb8243da6b24addc1ccc6a12c775cf27896daebe"
with TemporaryDirectory() as work:
    root = Path(work)
    with ZipFile(archive) as bundle:
        bundle.extractall(root)
    for name, expected in json.loads((root / "SHA256SUMS.json").read_text()).items():
        assert digest((root / name).read_bytes()) == expected, name
    lane = root / "sat-Z2"
    assert (lane / machine).read_bytes() == (here / machine).read_bytes()
    env = {key: value for key, value in os.environ.items() if not key.startswith("Z2_") and key != "PYTHONPATH"}
    for args in (["boundary48.py", "verify", "27", "48000000", "245"], ["native_irreflexive.py"]):
        subprocess.run([sys.executable, "-B", *args], cwd=lane, env=env, check=True)
    assert json.loads((lane / receipt).read_text()) == json.loads((here / receipt).read_text())
    assert (lane / "g27-log-48000000.json").read_bytes() == (here / "g27-log-48000000.json").read_bytes()
