# Pointed adjunction on the PA184 physical engine

**The smallest verified implementation here has 187 working states.** It runs the six-head register proof search used in the [191-state independence paper](../bb191-independence-20261128/README.md). Reusing two native decoder phrases saves three states. Reassigning the blank-tape startup transition saves one more.

All four tables implement the same register program. State 0 starts on a blank two-way tape, the alphabet is binary, and the next label after the last working state halts. Each line gives the current state, scanned bit, written bit, move and destination.

| Table | Working states | SHA-256 |
|---|---:|---|
| [Native phrases and shared startup](machine-187.tm) | 187 | `58241af4b9ce93fb5c01c47ecd6df519cf1fbdb6efd9b4f5d0195213efb2785f` |
| [Packed graft](machine-191.tm) | 191 | `42877eb6cbc27d48a66cb11cab2166ed55d8975360398c72795f3f028f8bb224` |
| [Comb graft with aliases](machine-193.tm) | 193 | `4fd7f2dc3c263a9988e197303a8c2d2e2942279ee4f144195c4876def4080a00` |
| [Comb graft before aliases](machine-196.tm) | 196 | `032ed2f4f7053799f74c27cdc1a0b40b1642d037dcc62f7521bd13a6e4779a24` |

In the PA196 source notation, membership has its container first. At the upper implication in the donated gate, replace `R(c,b) -> c` by `R(c,b) -> (not R(a,b) -> c)`. Classical disjunction gives the latter consequent as `R(a,b) or c`. Here the atom written `c` in a formula slot is the arbitrary formula input. The gate compiler reconstructs the original postfix word from the checked-in Lean source, performs the one replacement, and checks the old word and every operation outside the edited interval. Nine tokens occupy the former native slot 34. Only the address-prefix ancestors of that slot are rebuilt.

From the repository root, run the following command with Node.js. The verifier reads the three hash-pinned inputs already present under `machines/pa184/inputs` and compares all regenerated tables byte for byte.

```sh
node research-notes/pointed-adjunction-20261128/verify.cjs
```

The 187-state layout divides the nine tokens into four phrases with address prefixes `0, 10, 110, 111` inside slot 34. Native state 149 decodes `58 55 65 inc1` and state 82 decodes `49 inc1 65`. The last two phrases are `70` and `65`. In the resulting 188-state intermediate table, the verifier checks that the zero arm corresponding to original state 123 is spare. That arm becomes the blank-start transition. Later entries to the former state zero go to the state corresponding to original state 24. The [layout and startup mapping](native187.cjs) specify the entire change.

Each final table passes 7,050 literal phase cases and 3,964 comparisons between source and physical control-flow successors. All 58 rows of the unbounded register engine agree under the state renaming. On blank tape, the 187-state table reaches decoder state 148 at head position −121 after 44,181 steps. The tape has 186 ones, with registers initialized to `[2,0,0,0,0,0,0,0,0]`. All 187 working states are graph-reachable. Of its 374 transitions, one enters halt. [Validation results](validation.json)

The 191-state paper proves in EFA that an ordinary Q refutation would make the search halt, and that a halt would yield an ordinary EFA refutation. The verifier checks the 187-state implementation against the same source, dispatch and return points, register kernel and initial frame. Its longest checked phase also takes 142 steps. These finite checks and the paper's register simulation induction carry both implications to the new table with the same elementary computation bounds. Substituting 187 in the paper's numerical Busy Beaver argument gives the SEFA conclusion that neither EFA nor B proves an exact value of BB(187), where B is IΔ₀ + Ω₁. The reverse implication from a halt to ordinary Q inconsistency over EFA remains open. [Paper and proof outline](../bb191-independence-20261128/README.md)

## Earlier wrapped-Q decoder

The separate [616-state wrapped-Q table](wrapped-q-616/machine.tm) simulates a different 6,875-instruction source. That search passed through a 647-state quotient of the 695-state candidate and a 625-state SAT quotient of the 689-state donor. Short physical transition sequences replaced by single steps, followed by additional state identifications, produced the retained 616-state table. Its SHA-256 is `d9b859cc4cbfe6137bc14503d0ae80594034441f0050723b942731466d963945`.

With Python 3.10 or later, the following command checks that the named and dense tables agree, reconstructs the reachable register domains, and replays the supplied symbolic witnesses. It uses the repository's independent tape checker under `research-notes/sat-nf-update-20261128`.

```sh
python -B research-notes/pointed-adjunction-20261128/wrapped-q-616/verify.py
```

The wrapped-Q initialization takes 67,746 literal steps. All 8,914 symbolic domains and 20 pump rules passed. The ordinary-Q proof calibration for this route is separate from both its physical simulation and the pointed-adjunction gate above.
