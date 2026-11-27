"""Check the exact two-row explosion extension against the archived G rules.

A supplied False premise is a hypothetical interface. This test does not
construct a Q refutation.
"""
import hashlib
import importlib.util
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
SOURCE = HERE.parent / "busy-beaver-release/research-notes/k215-optimization/lanes/logical-basis/bb195-metatheory/ordinary-q-flat-verifier.py"
spec = importlib.util.spec_from_file_location("explosion_g", SOURCE)
g = importlib.util.module_from_spec(spec)
sys.modules[spec.name] = g
spec.loader.exec_module(g)

def extension_rows(previous_count, target):
    if previous_count < 1:
        raise ValueError("at least one previous row ending in False is required")
    return [(3, g.I(g.F, target), ()),
            (9, target, (previous_count, previous_count - 1))]

targets = [g.F, g.I(g.F, g.F), g.Eq(g.Z, g.Z),
           g.Q(17, g.Eq(g.V(17), g.V(17)))]
a = g.Eq(g.Z, g.Z)
for _ in range(12):
    a = g.I(g.Q(41, a), g.F)
    targets.append(a)

checks = 0
for count in (1, 2, 7, 65):
    for target in targets:
        # Prior lines are not asserted to have proofs. Only the new local
        # inference is checked under the required last-formula interface.
        previous = [g.I(g.F, g.F)] * (count - 1) + [g.F]
        budget = g.Budget(g.Limits(fields=100000, depth=1000, work=1000000))
        for rule, formula, annotations in extension_rows(count, target):
            assert g.valid_row(rule, formula, annotations, previous, budget)
            previous.append(formula)
        assert previous[-1] == target
        checks += 1

receipt = {
    "status": "PASS",
    "scope": "local two-row extension only; hypothetical earlier False root",
    "checked_interfaces": checks,
    "sha256": {
        SOURCE.name: hashlib.sha256(SOURCE.read_bytes()).hexdigest(),
        Path(__file__).name: hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    }}
(HERE / "explosion-circuit-interface-checks.json").write_text(
    json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
print(json.dumps(receipt, indent=2))
