# Research notes for the 229-state construction

[Paper](reinhardt229.pdf) · [Literal gate expressions](replay.txt) · [Layout](layout.json) · [Search](SEARCH.md)

## What saved states

The comparison is with the [273-state machine](../reinhardt273-20261217/README.md). The checkers start from the [no-DC trial 61 of R287](https://github.com/maxilism/busy-beaver-research/tree/105a508ab3e6a1fd0402020d864da0129cb0f91c/support/verification/bb-x-2/reinhardt-287-336-milestones). That directory supplies the address subtrees and existing transition rows. The proof uses the new machine's own instructions and axioms.

* **Remove a whole command.** A pure formula code carries a provable upper bound on its free labels. A membership atom seeds its own certificate with the atom number as the bound. Implication followed by a binder lowers the bound by one. At bound 2 only the two input names can be free. This puts the elementarity instance in the main axiom body and removes a separate dispatch case.
* **Reuse four fixed names.** The two raw graph atoms have output first. They project to two ordinary binary relations using disjoint pairs of names. Cross preservation for pure equality makes both total relations the same function. A graph output containing its input supplies movement after the marked quotient, even if different raw objects collapse to the same set.
* **Preserve the register program while sharing decoder states.** The selected parenthesization of the emitter has 202 internal nodes and depth 32. The physical table before folding has 240 states. Nine disjoint folds give 231. Reusing a path in the initial configuration saves two more. The physical fold count belongs to this layout. It does not measure a lower bound on possible layouts.

## Points that needed separate checks

1. A seed whose code is small cannot simply be promoted to an arbitrary label bound. Section 8 of the paper replaces a membership test by a singleton-based test with two new binders. Each leaf then has a large enough label. Implication and binding use the resulting literal codes. Semantic equivalence alone licenses no change to a certificate.
2. Raw inequality has no general substitution rule. Section 6 recovers transport through the two membership tests, with a fresh copy for possible diagonal arguments. Section 7 obtains the two guarded witnesses in the order of the actual boxes. Stability is used at wholly absent names. Treating a bound occurrence as absent would leave a gap.
3. The guards allow the input and output names of the hull to coincide. The ordinary proof for this case uses an empty hull or a singleton. In the converse, mixed formulas can contain the graph predicates, so the hull is instantiated on their expansions with fresh names and a padded code. The marked selection argument works with duplicate raw empties.
4. The proof compiler has an easily missed ordering constraint. A generalization at a nonzero label loads the label with a failed detachment **before** the shift that retrieves the formula. Reversing these two operations loses the formula. An equality in the second guard consumes one extra raw operand. The final compiler inserts it and preserves the suffix.
5. The elementary direction starts with a supplied finite computation. It never has to build the enormous payload for an arbitrary proof. In the other direction ZFR proves a single implication, and EFA checks uses of its fixed proof. This difference is essential to the numerical conclusion.

## Evidence and limits

| File | What the replay checks |
|---|---|
| [verify.py](verify.py), [rmcheck.py](rmcheck.py) | Pin the predecessor manifest and layout, rebuild the table, recover the literal instructions, match all 1,076 exterior and 3,747 body records, check the 376 postfix operations and compare the nine clauses in their actual grouping. |
| [controls3.py](controls3.py) | Exercise command, reset, stack, guard, load and raw-suffix behavior, including 13 generalization labels. Some large derivations are tested symbolically with explicitly open premises. Injected test premises are absent from the blank-tape machine. |
| [check_229.py](check_229.py) | Resolve addresses independently, stop before the register region, and test every decoder return at widths 32, 40, 64 and 181. This includes both exits of each of the 1,952 decrement sites. |
| [audit_frames.py](audit_frames.py) | Compare whole tapes at every site on zero, positive and mixed registers. Also check the two complete blank-tape checkpoints at steps 7,266 and 71,882. |
| [probe_229.py](probe_229.py) | Run 19,080 arithmetic examples using the published transitions. Section 3 supplies the argument for unbounded registers. |
| [check_folds.py](check_folds.py), [folds.cnf](folds.cnf) | Enumerate the 19 local options and 51 conflicts. Check the recorded nine folds against the reconstructed clauses and verify the launch replacement. |

All five commands in the [README](README.md) passed in a clean temporary directory populated only with the release scripts, data and manifest-listed upstream files. The regenerated tables and recorded primary and whole-tape logs agreed. The direct table checks do not depend on the SAT optimizer. The development search used CaDiCaL as described in [SEARCH.md](SEARCH.md). This package preserves the selected layout, finite SAT instance and replay. Exploratory search runs are omitted.

The [20-page paper](reinhardt229.pdf) contains the ordinary soundness and completeness arguments, the syntactic resource estimates and the seven conditional transfers. The manuscript on [dependent choice and Reinhardt embeddings](https://github.com/elliotglazer/astra-6-3-math/tree/d290e0f2a78e527d6469440616fd3d61fc9b0606/reinhardt-dc) enters only the comparisons with the seven ZFC extensions. Its conservation theorem remains an external paper dependency. Finite tests do not check the model construction or metamathematical proofs. The pinned [ZF173 Lean source](https://github.com/google-deepmind/cryptids/blob/b4d84c3c5a9561a5b5eaac611262014a367e8446/Cryptids/Semantics/Zf173/CGB2Core.lean) supplies reusable pure proof templates. The new six-tag derivations and their application are justified on paper.

This is a consolidated mathematical handoff. The source, replayable evidence and checksums are included. Working drafts were integrated into the paper. No separate reconstruction from a missing transition table was required. Nonmathematical session information and unrelated experiments are omitted.
