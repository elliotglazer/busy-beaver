"""Replay the 242-state table with the enclosed standard-library verifier."""
from pathlib import Path
from tempfile import TemporaryDirectory
from zipfile import ZipFile
import hashlib
import json
import os
import subprocess
import sys

here = Path(__file__).resolve().parent
if not __debug__: raise RuntimeError("Assertions must be enabled")
archive = here.parent / "sat-z2-update-20261128" / "Z2-245-replay.zip"
machine = "g27-l58000283-242.tm"
receipt = "g27-l58000283-242-verified.json"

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
    for name in ['boundary48-58000283.json', 'g27-l58000283-242.tm', 'g27-l58000283-242.json']:
        (lane / name).write_bytes((here / name).read_bytes())
    assert digest((here / machine).read_bytes()) == "25bbb7fb11e3f61a925eae0f2abe73d10b5e8a3d95c9fbd60915cf5221880f4e"
    old=json.loads((lane / 'boundary48-48000000.json').read_bytes())
    new=json.loads((lane / 'boundary48-58000283.json').read_bytes())
    assert old['seed']==new['seed'] and old['cuts']==new['cuts']
    env = {key: value for key, value in os.environ.items() if not key.startswith("Z2_") and key != "PYTHONPATH"}
    graph_check = """
from boundary48 import build, variant, assemble
from build import window
from pathlib import Path
import json
def graph(index):
    cfg = json.loads(Path(f'boundary48-{index}.json').read_bytes())
    raw, expected = build(assemble(variant()), cfg)
    rank = {p:i for i,p in enumerate(sorted(expected))}
    assert len(rank) == len({window(p) for p in rank}) == 4054
    assert all(len(p) <= 37 and '0000000' not in p for p in rank)
    assert all(not b.startswith(a) for a,b in zip(sorted(rank),sorted(rank)[1:]))
    return [(expected[p][0], tuple(rank[r] for r in expected[p][1])) for p in rank]
assert graph(48000000) == graph(58000283)
print("All 4,054 instruction labels and ordered successors agree under address renaming.")
"""
    subprocess.run([sys.executable, "-B", "-c", graph_check], cwd=lane, env=env, check=True)
    for args in (["boundary48.py", "verify", "27", "58000283", "242"], ["native_irreflexive.py"]):
        subprocess.run([sys.executable, "-B", *args], cwd=lane, env=env, check=True)
    assert json.loads((lane / receipt).read_text()) == json.loads((here / receipt).read_text())
    assert json.loads((here / 'g27-log-58000283.json').read_bytes())['best']==242
