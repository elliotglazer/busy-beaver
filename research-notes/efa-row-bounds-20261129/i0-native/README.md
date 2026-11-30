# Two native 451-counter searches

The history presentation has a **537-state** binary table. The double-powerset presentation has a **529-state** table. Both start with Chang's register interpreter and keep the part of his Berkeley printer that expresses an elementary self-embedding. These are measured machines. Ordinary I0 calibration in EFA is still a paper obligation.

| Presentation | Native formula operations | Reachable states before minimization | Final states | SHA-256 |
|---|---:|---:|---:|---|
| Level history | 1,084 | 560 | 537 | `385dee549c04d6fe97e2e8b06bde5cd0ea2c8dbf3e93aa0bb27529e5171250e7` |
| Double powerset of an ordinal | 1,042 | 549 | 529 | `1498c290bc74a5a29ca02002b96139326ad65a345a03f859bb2c95effa0fa6d1` |
| Same double powerset, one formula | 1,006 | 538 | 517 | `8fae9ff6d5c2d349ffa4db13e251ca88040f88203b11f99183de72e58dffd09d` |
| Double powerset of a transitive set | 953 | 532 | 511 | `22b7e5325b99838de8d20579158f65e6d3282b3429e13245d3e8ab3ee08a2215` |

[History table](rank-candidate.tm) · [verification receipt](receipt.json) · [double-powerset table](powerset-candidate.tm) · [verification receipt](powerset-receipt.json)

The **517-state** variant writes the same double powerset using one formula, ∀x (x ∈ d ↔ ∀y ∈ x, y ⊆ a). The 529-state version introduces the intermediate powerset as a witness. The 517-state quotient passed the same startup and whole-formula checks, with 641 physical decoder contexts examined. [517-state table](double-candidate.tm) · [verification receipt](double-receipt.json)

With d the double powerset of a, the single atom a ∈ d says a is transitive. Using that atom in place of ordinal(a) gives the **511-state** variant. It has the same marked-chain condition. One consequence of that condition is that a is wellorderable. Code each injective ordinal history into a by taking its range as the marks, and tagging the graph outside a. Inclusion of the resulting codes is initial-segment extension. If the union of the chosen chain misses an element, appending it supplies an upper bound with a fresh mark. The reverse interpretation of the resulting elementary-embedding condition still needs an independent audit. [511-state table](transitive-candidate.tm) · [verification receipt](transitive-receipt.json)

## The changed axiom

Write M(a,d) for Chang's open subformula asserting that d admits an elementary self-map which moves some member of a. The two free numeric variable labels in the literal printer are 0 for a and 1 for d.

Write C(v) for this set-theoretic assertion. For every family A there is a subfamily C linearly ordered by inclusion such that whenever an x in A contains every member of C as a subset, every mark in x ∩ v belongs to some member of C. The marks may be arbitrary members of v. The assertion requires neither pairs nor a function predicate in the printed formula.

The history table searches the native ZF calculus with one additional axiom. It asks for d and a such that M(a,d), C(a), and both conditions below hold.

1. Some set h contains d and every level l in h has exactly the subsets of its earlier levels as elements. Explicitly, x ∈ l iff there is b in h ∩ l with x ⊆ b.
2. Some w in d contains all members of d as subsets, a belongs to w, and a contains all members of w as subsets.

Well-founded induction in ZF gives the usual level-history interpretation. Thus d has two predecessor levels, with a the second predecessor. In the downward construction from I0, a can be Vλ for the limit of the critical sequence. The critical point belongs to Vλ and witnesses the native moved-point clause. The derivation of the ordinary I0 statement from suitable rank-embedding and dependent-choice hypotheses uses additional set theory. The literal table does not check that derivation. [Set-theoretic transfer under discussion](../I0.md) · [Schlutzenberg's consistency theorem](https://arxiv.org/html/2006.01077v4)

For the other table, the added axiom asks that a be an ordinal, that d be the double powerset of a, and that C(a) and M(a,d) hold. Its reverse interpretation into the ordinary rank-embedding presentation requires a separate argument about coded well-founded structures. The 529-state count alone makes no claim about a numerical I0 bound.

## Native extraction and physical verification

The pinned 451 emitter has 740 logical operations. Operation indices below start at zero and stop just before the right endpoint. Instructions [0,50) perform the incoming cleanup and emit Foundation. Instructions [79,730) emit the closed-over-parameters part M(a,d) using the original 451 assignment universe, atomic relation clause, cylindric closure and identity comparison. There are ten calls to the native shared function-evaluation macro in the original emitter. This macro uses the fixed bound labels 6, 7 and 8. The new source's allocator reserves these labels. The native embedding body receives the same two free labels as before. [Original literal-to-formula comparison](https://github.com/jamesyc/BusyBeaver/blob/88c1fdbbddb1f9759d9a12a6345acfecfbcdcbfc/I0-451/ProofSources/I0451/Commands/ExtraMeaning.lean) · [Readable native set formulas](https://github.com/jamesyc/BusyBeaver/blob/88c1fdbbddb1f9759d9a12a6345acfecfbcdcbfc/I0-451/ProofSources/I0451/Logic/SetSentences.lean)

The [extractor](donor.py) reads the pinned packed decoder graph and reconstructs its register instruction tree. The [independent formula check](check_formula.py) removes exactly the outer ∃a ∀d Berkeley condition, reproduces the original literal sentence by putting that condition back, and compares the entire replacement against the intended formula with bound variables resolved. Symbolic replay checks that the new block leaves Foundation above the old top and old stack, places the new axiom on top, and cleans its parameter registers. The native logic axioms, axiom-generator and contradiction test are inherited from Chang's machine.

The [physical compiler](build.py) replaces the unique occurrence of EXTRA in the register program. It reuses the original two-bit-context decoder when the original cursor's complete instruction tree matches the desired tree. Each new sequence node either reads one address bit in a new physical state or enters a retained donor subtree. At boundaries where a long run of address zeroes could resemble the unary register delimiter, the compiler can insert a scratch-register clear. Its scratch register is already zero by the inherited closed-block contracts. Branches, projection of native register operands, exit depth and the distinction between a one-cell and two-cell jump erase are checked on a literal tape window. The history build checks 661 controls with their two previous address bits; the double-powerset build checks 647. Both new roots have height 85 and a maximum zero-run of seven. The original verified root tolerates height 94 and the same zero-run bound. The checker establishes the jump-marker and decrement-marker constraints on every path.

The [minimizer](minimize.py) keeps all raw rows used by decoder-window verification and all transitions reachable from boot or a runtime entry before the next dispatch. For each retained row it checks the write bit, move and mapped target in the final quotient. All 127 startup dispatcher visits matched the donor in head position and full tape contents, through the donor's permanent frame with slot 107. The literal boot took 39,753 transitions to its first dispatch and 149,047 transitions through the last checked frame. The quotient also matched its unminimized candidate at every corresponding startup step count. Later register interpretation uses the inherited contracts and the newly checked decoder tree. An end-to-end kernel proof for the new tables has not been run.

## Reproduce

Use Python 3 with the standard library and a local copy of jamesyc/BusyBeaver containing commit `88c1fdbbddb1f9759d9a12a6345acfecfbcdcbfc`. Set `CHANG_REPO` to that checkout if it is not the sibling directory `chang-large-cardinal-review`.

- Run `python -B build.py cached` for the history table.
- Set `RANK_PRESENTATION=powerset` and run the same command to produce the double-powerset table.
- Set `RANK_PRESENTATION=double` for its 517-state single-formula implementation.
- Set `RANK_PRESENTATION=transitive` for the 511-state variant.

The upstream 451 theorem has a different hypothesis concerning consistency. The new searches target ordinary proofs in ZF plus their displayed extra axiom. Moving from these artifacts to the requested `EFA + Con(ZFC + I0)` numerical bound requires the indicated syntactic interpretations of this precise axiom and a verification of the new literal proof search at the required arithmetical strength.

