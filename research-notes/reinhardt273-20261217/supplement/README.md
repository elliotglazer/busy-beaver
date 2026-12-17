# Lean check of the changed graph clauses

Run `lean -DwarningAsError=true ReinhardtGates.lean` with Lean 4.35.0. Only `Init` is imported. To reproduce [audit.txt](audit.txt), append the following lines to a temporary copy and run Lean on that copy.

```lean
#print axioms Reinhardt273.inclusion_code
#print axioms Reinhardt273.graph_congruence_iff
#print axioms Reinhardt273.swap_premises_iff
#print axioms Reinhardt273.purity_implication_iff
#print axioms Reinhardt273.graph_recovery
```

The clause references are the revised gates in [verify.py](../R273/verify.py) and the original `sPElem2Star` in [calculus_rdc_v8.py](https://github.com/maxilism/busy-beaver-research/blob/105a508ab3e6a1fd0402020d864da0129cb0f91c/support/verification/bb-x-2/reinhardt-287-336-milestones/calculus_rdc_v8.py).

The main theorem `graph_recovery` starts with an arbitrary type of equality classes, ordinary membership and a binary relation for the embedding graph. Its assumptions are the permuted Extensionality clause, the negative formulation of totality and one detached preservation clause for inclusion after dropping vacuous binders. The two candidate images are quantified independently. It derives the omitted functionality clause in negative form and proves equivalence of the new and old nonidentity tests. All five theorems check without axioms.

This supplement leaves construction of the quotient, extraction of the printed clauses, the machine simulation and the arithmetic proof to the [paper and replay](../R273/PROOF.md). It is separate from the R273 manifest.

