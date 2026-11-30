"""Confirm that the source audit rejects a wrong modality, binder or graph."""
from copy import deepcopy
import json
import tempfile
from pathlib import Path
import forward332

original = forward332.PIN
source = json.loads((original / "source-and-covered.json").read_text())
table = (original / "machine.tm").read_bytes()

def replace_once(node, old, new):
    if isinstance(node, list):
        for index, child in enumerate(node):
            if child == old:
                node[index] = new
                return True
            if replace_once(child, old, new):
                return True
    return False

mutations = (
    (["Q", ["Q", "D", "H"], "H"], ["Q", ["Q", "D", "H"], "D"]),
    (["E", 3, 3], ["E", 2, 2]),
    (["E", 2, 1], ["E", 1, 2]),
    (["E", 15, 15], ["E", 11, 11]),
)

with tempfile.TemporaryDirectory() as name:
    trial = Path(name)
    forward332.PIN = trial
    (trial / "machine.tm").write_bytes(table)
    for old, new in mutations:
        candidate = deepcopy(source)
        assert replace_once(candidate["term"], old, new)
        (trial / "source-and-covered.json").write_text(json.dumps(candidate))
        try:
            forward332.audit_tree()
        except AssertionError:
            continue
        raise RuntimeError(f"Gate audit accepted a mutation of {old!r}.")
print("All four gate mutations were rejected.")
