import contextlib
import io
import json
from pathlib import Path
import runpy
import sys

if not __debug__:
    raise RuntimeError("Enable assertions")
physical, release = map(Path, sys.argv[1:])
calibration = physical.parent / "calibration"
sys.argv = [str(release / "verify.py"), str(physical), str(release)]
stream = io.StringIO()
with contextlib.redirect_stdout(stream):
    new = runpy.run_path(sys.argv[0], run_name="__main__")
assert json.loads(stream.getvalue()) == json.loads((release / "receipt.json").read_bytes())
assert new["size"] == 338
assert new["sha"](release / "machine.tm") == "e123856688b33eabbe23ba6e63b8fe10899485a872ed99852c713da3251b339f"
n = new["n"]
check = runpy.run_path(str(calibration / "check_source.py"), run_name="__main__")
gate = check["record"]
assert n.gateword == gate["word"] and json.loads(json.dumps(n.gate)) == gate["gate"]
assert json.loads(json.dumps(n.heads(n.eq))) == check["four"](check["Eq"])

from ports import mapped, bind, pieces
from build import window

left = pieces(mapped(bind[75][1]), mapped(bind[163][2]))
right = pieces(mapped(bind[164][1]), mapped(bind[304][2]))
assert len(left) == len(right) == 7
assert all(not (a.startswith(b) or b.startswith(a)) for a in left for b in right)
old = runpy.run_path(str(physical / "source/native-grammar.py"))
old["configure"](n, 27)
raw, before, _ = n.compile_two(0)
after = new["events"]
rename = dict(zip(sorted(before), sorted(after)))
assert len(rename) == len(before) == len(after) == 7152
assert sum(a != b for a, b in rename.items()) == 5919
assert sum(len(ds) for op, ds in before.values()) == 9832
for a, b in rename.items():
    op, ds = before[a]
    assert after[b] == (op, [rename[d] for d in ds])
for events in (before, after):
    assert len({window(a) for a in events}) == 7152
q, h, tape = n.startup(raw, 44269)
assert n.startup(new["raw"], 44269) == (q, h, tape)
bits = sum(1 << i for i in range(47) if h - 38 + i in tape)
assert window("100000") == bits and rename["100000"] == "100000"
print("KP350 and KP338 register graphs and initial frames agree")
