# Decoder search and checks

## Scope

The goal is to reduce the binary state count without altering either proof predicate. The original numerical rule systems and the proofs interpreting them are in [Scaled](https://github.com/elliotglazer/busy-beaver/blob/dd11d06009448125fd3fcaaf51a7d1befcbb5cb6/research-notes/records-20261220/SEFA181/Scaled.pdf) and [Products](https://github.com/elliotglazer/busy-beaver/blob/dd11d06009448125fd3fcaaf51a7d1befcbb5cb6/research-notes/records-20261220/Z194/Z194.pdf). The [new paper](JointRouting.pdf) treats all machine-specific changes.

## How the layouts were found

We used a rotating binary tree whose leaves spell the entire postfix program. A rotation preserves the order of the leaves. Equal subtrees may have different uses following a 0 or a 1. We split by this incoming bit before pairing. When both outgoing targets agree the paired state is free to serve both occurrences directly. A differing target can sometimes be reached by reversing to read the incoming bit again and returning to interpret the present bit. A second reversal can use a constant earlier bit. This admits routings that are invisible to counting distinct subtrees.

For a fixed tree we formed a bipartite graph of prospective pairings between the two incoming bits. A matching gives an optimistic score. The Boolean refinement uses a variable per pairing, at most one per vertex, and conditional choices of relays for every conflicting transition. A relay requiring a still-direct edge excludes uses that would change it. When an additional relay changes the behavior on the opposite history, its required edges must remain available. The solver can use an already paired state as a relay if the earlier bits on its callers distinguish the two required uses. A cardinality constraint counts saved labels. We rejected cyclic justifications and tested the remaining transition tables from scratch. The search explored more programs than the fixed words ultimately used. No permutation, orientation change or additional axiom enters either final certificate.

The Zermelo search first reached 193, then 192, then 191. The last reduction came from extending the relay options beyond the one-bit matcher. A 179-state SEFA proposal failed the physical controller test. A satisfying Boolean model for the routing constraints alone gives no theorem about the resulting machine. The signed layout is sufficient to reconstruct each accepted result without rerunning the stochastic search or installing a SAT solver.

## Numbers that distinguish the checks

| Item | SEFA180 | Z191 |
| --- | ---: | ---: |
| Decoder entry / header / reset in layout labels | 91 / 59 / 16 | 102 / 22 / 29 |
| Physical table rows | 360 | 382 |
| Blank steps to the seven-slot cut | 433,500 | 432,506 |
| Counter sites | 2,998 | 3,984 |
| Distinct 50-bit issued windows | 2,707 | 3,592 |
| Entry plus successful and failed returns | 4,398 | 5,845 |
| Extra tests of L / C / O | 58 / 2 / 3 | 78 / 2 / 3 |
| Triples with separate masks | 202,816 | 270,272 |
| Cached phase inputs on the separate-mask traversal | 4,106 | 5,452 |
| Largest phase in window moves | 351 | 351 |
| Maximum number of extra tests in a phase | 2 | 2 |

An independent check reconstructed the Zermelo rules directly from their terms and traced the pre-issue windows from the literal binary edges. A second SEFA analysis propagated sets of exact positivity masks as well as their upper envelopes. The two checks allow the missing cursor register to install a zero by debiting the packed stack once. Both machines reach a 581-mark configuration with state 127, head at −10 relative to the start, padding 444, address 342 and initial header 993. Reusing the older 333-move estimate would fail. One explicit Z191 phase from state 25 and address 246 reaches an extra L test after 113 window moves, an extra C test after 236 and a B test after 351.

## Proof dependencies

- For the elementary forward conversion, the SEFA printer writes tower instances in the target proof. A tower whose height depends on the proof code need not be computed by the printer. The reverse use of rank reduction occurs inside SEFA.
- The Zermelo argument uses the exceptional product hull, the construction of Infinity, and uniform satisfaction on least coded representatives for Separation. The ground constructions take values in fixed sets. The printer on alarms is elementary. The implication from absence of an alarm to consistency is internal to Z.
- Both new executions obey the same guard on the last row. The one potentially disallowed output is discarded. The bottom value two created during launch is consumed before observation. Both points matter for the implication from halting to a refutation.
- The fixed internal implication from divergence to ordinary consistency can be appended to any purported proof of a numerical upper bound once padding and a concrete finite prefix are certified. This last syntactic construction is elementary for both theories.

The finite verifier checks the literal machine data. The implications for unbounded histories and arbitrary proof codes are proved in the paper together with its cited sources.
