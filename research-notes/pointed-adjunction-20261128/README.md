# Pointed adjunction on the PA184 physical engine

**Subsequent result.** The [191-state independence paper](../bb191-independence-20261128/README.md) supplies the two one-way reductions needed to prove numerical non-determination by EFA and B in SEFA. The earlier checkpoint below records the evidence available before that proof. An equivalence with ordinary Con(Q) in EFA remains open.

The smallest table here has **191 working states**. The three tables implement the same modified register program. In each one, state 0 starts on a blank two-way tape, the alphabet is binary, and the next label after the last working state halts. Each line gives the current state, scanned bit, written bit, move and destination.

| Table | Working states | SHA-256 |
|---|---:|---|
| [Packed graft](machine-191.tm) | 191 | `42877eb6cbc27d48a66cb11cab2166ed55d8975360398c72795f3f028f8bb224` |
| [Comb graft with aliases](machine-193.tm) | 193 | `4fd7f2dc3c263a9988e197303a8c2d2e2942279ee4f144195c4876def4080a00` |
| [Comb graft before aliases](machine-196.tm) | 196 | `032ed2f4f7053799f74c27cdc1a0b40b1642d037dcc62f7521bd13a6e4779a24` |

In the PA196 source notation, membership has its container first. At the upper implication in the donated gate, replace `R(c,b) -> c` by `R(c,b) -> (not R(a,b) -> c)`. Classical disjunction gives the latter consequent as `R(a,b) or c`. Here the atom written `c` in a formula slot is the arbitrary formula input. The gate compiler reconstructs the original postfix word from the checked-in Lean source, performs the one replacement, and checks the old word and every operation outside the edited interval. Nine tokens occupy the former native slot 34. Only the address-prefix ancestors of that slot are rebuilt.

From the repository root, run the following command with Node.js. The verifier reads the three hash-pinned inputs already present under `machines/pa184/inputs` and compares all regenerated tables byte for byte.

```sh
node research-notes/pointed-adjunction-20261128/verify.cjs
```

All three tables replay the 44,181-step blank initialization to the canonical head, tape and register frame. Each passes 7,050 literal phase cases and 3,964 comparisons between the source and physical control-flow successors. The 58 rows of the unbounded register engine agree under the state renaming. See the [validation results](validation.json).

These results establish the physical implementation of the modified register program. An ordinary-Q consistency theorem additionally needs the translation between the gate calculus and ordinary proofs, with the bounds appropriate to the base theory. No such theorem follows from the state count or the physical checks alone.

## Earlier wrapped-Q decoder

The separate [616-state wrapped-Q table](wrapped-q-616/machine.tm) simulates a different 6,875-instruction source. That search passed through a 647-state quotient of the 695-state candidate and a 625-state SAT quotient of the 689-state donor. Short physical transition sequences replaced by single steps, followed by additional state identifications, produced the retained 616-state table. Its SHA-256 is `d9b859cc4cbfe6137bc14503d0ae80594034441f0050723b942731466d963945`.

With Python 3.10 or later, the following command checks that the named and dense tables agree, reconstructs the reachable register domains, and replays the supplied symbolic witnesses. It uses the repository's independent tape checker under `research-notes/sat-nf-update-20261128`.

```sh
python -B research-notes/pointed-adjunction-20261128/wrapped-q-616/verify.py
```

The wrapped-Q initialization takes 67,746 literal steps. All 8,914 symbolic domains and 20 pump rules passed. The ordinary-Q proof calibration for this route is separate from both its physical simulation and the pointed-adjunction gate above.
