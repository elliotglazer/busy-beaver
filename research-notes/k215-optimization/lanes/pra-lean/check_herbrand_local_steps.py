"""Bounded checks of Boolean steps, not a Herbrand or Lean proof."""
from itertools import product
import json

cases = list(product((False, True), repeat=4))
for a1, b1, a2, b2 in cases:
    premise = (a1 and b1) or (a2 and b2)
    merged = (a1 or a2) and (b1 or b2)
    assert not premise or merged

and_cases = list(product((False, True), repeat=5))
for c1, c2, c, a, b in and_cases:
    premises = (not c1 or c) and (not c2 or c) and (c1 or a) and (c2 or b)
    assert not premises or c or (a and b)

# Reject the tempting but invalid choice of only the first branch's context.
wrong_counterexamples = []
for c1, c2, a, b in cases:
    if (c1 or a) and (c2 or b) and not (c1 or (a and b)):
        wrong_counterexamples.append([c1, c2, a, b])
assert wrong_counterexamples

# One axiom-chain proof checks the witness example's propositional finish.
for atom in (False, True):
    instance0 = atom
    instance1 = not atom
    implication_chain = (not instance0) or (not instance1)
    assert implication_chain

print(json.dumps({
    "status": "PASS_BOUNDED_BOOLEAN_CHECKS_ONLY",
    "conjunction_merge_assignments": len(cases),
    "and_rule_context_assignments": len(and_cases),
    "single_context_negative_control": wrong_counterexamples[0],
    "witness_example_assignments": 2,
    "claim": "Checks finite Boolean substeps, not arbitrary extraction or Lean verification."
}, indent=2))
