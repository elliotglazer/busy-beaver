# Zermelo machines with 265 and 272 working states

November 27, 2026. Both machines target ordinary syntactic consistency of Zermelo set theory with Infinity, Foundation and full first-order Separation. Each uses a single schema with a power bound, on the numerical proof-search backend of Chang's ZF192. The ordinary consistency calibration has a paper argument. The exact binary tables have reproducible implementation checks.

| Construction | Working states | Formula operations | Native source sites | Dispatch and return windows |
|---|---:|---:|---:|---:|
| [Finite-cardinal interpretation](results/small-anchor-frege-fuse-cut42x5.tm) | **265** | 312 | 4,542 | 10,330 |
| [Ordinary inductive set in the ambient quotient](results/small-anchor-select-cut40x5.tm) | **272** | 380 | 5,286 | 12,016 |
| [Unchanged Z352 formula with improved layout](results/unchanged-Z.tm) | **325** | 795 | 7,283 | 16,472 |

Each table starts at state 0 on an all-zero two-way-infinite tape. Each working state has one row for each of the two read symbols. Rows list state, symbol read, symbol written, direction and next state. The halt label equals the number of working states and has no rows. The 265-state table has 530 rows. These are best counts observed in this search. No lower bound is claimed.

## Where the original 160 states went

Z352 has 165 final states containing an original donor control ID and 187 containing only newly introduced controls. These disjoint counts sum to 352. Of the 192 original working IDs, 174 occur in the projection, merging into the 165 surviving classes. Three of these classes also contain new IDs. Compared with ZF192 the net increase is 187 − (192 − 165) = 160. The donor's dispatch entry is rewritten, so tracing an ID counts its origin without asserting identical transitions. The untrimmed Z splice had 388 states. In the 265-state table, 168 final states contain a donor ID and only 97 contain splice IDs alone. Thus the new 73-state gap is 97 − (192 − 168). [Recorded measurements](Z352-costs.json)

| Piece of the old Z formula | Constructor operations |
|---|---:|
| Infinity | 381 |
| Extensionality | 212 |
| Power-bounded filter | 116 |
| Two atomic vacuity clauses and equality symmetry | 57 |
| Connectives joining the pieces | 29 |
| **Total** | **795** |

The two separate set axioms cost 593 of 795 operations. These counts are additive at the formula level. Physical controls are shared among operations. Re-emitting the original K formula with the same general-purpose layout search gave 229 states, against 192 in Chang's native layout. Repacking the identical Z352 formula gave 325. In the same layout comparison, suppressing Infinity gave 276, suppressing Extensionality gave 300, and suppressing both gave 240. Those omissions measure implementation cost and change the theory. The combined schema retains both mathematical requirements. [Search measurements](experimental-counts.json)

## What changed

The power-bound test already checks x⊆a. Adding the reverse test at its endpoint makes coextensional objects interchangeable in membership. Infinity is placed on the same witness at the empty bound. The cheaper gate uses the true filter there to obtain a transitive inhabited set with no inclusion-maximal member. The alternate gate closes under each successor that passes the filter. The proofs giving ordinary Z in both cases are in [INTERPRETATION.md](INTERPRETATION.md). [Independent finite-cardinal construction](FREGE-REVIEW.md)

For the smaller table the compiler retains the first 42 and last five of the original 141 native gate operations. It replaces the intervening 94 operations by 265 operations of the new word. This last figure happens to equal the final state count. For the alternate table it retains the first 40 and last five, and replaces the remaining 96 by 335. For both machines it keeps the donor's 164 operations before the gate. The compiler checks the copied prefix and suffix against the donor's literal operations, emitted leaf order and every outside edge into the splice. It then replays every native address and both outcomes of each register decrement.

Before physical control merging the two new tables have 296 and 302 reachable working states. On the 265-state candidate the checker verifies 543 covered source state/symbol pairs against the exported table. The 272-state candidate has 555. The replay includes the entire blank startup through step 44,269, where it compares the head and the full tape. Each proof also checks the register-kernel coverage inherited from the donor. An independent formula specification compares scope and Boolean structure. An end-to-end internal PRA proof connecting ordinary Con(Z) to these exact binary executions is still open. [Verification receipts](verification.json)

## Reproduction

Use Python 3 on a checkout with this directory and its sibling z-diagonal-chang-20261127. That sibling contains the versioned physical donor, original Z352 program and compiler.

    python -B verify.py
    python -B costs.py

The first command regenerates the recorded tables, verifies their hashes, checks the certificates and rejects an intentionally changed startup write. The second recomputes the old state and formula-cost accounting. To rebuild one winning layout from its input, run these commands from this directory in a scratch checkout.

    python -B -c "from search import search; search('small-anchor-frege-fuse-cut42x5',[10241])"
    python -B -c "from search import search; search('small-anchor-select-cut40x5',[10060])"

The results directory records both the full symbolic formula and its literal sequence of operations for each released machine. A list of experimental modes and their best observed counts is included for reproducing the design search. The independent reviewer audited the seed interpretation and the endpoint transfer. The coordinator implemented the compiler and table replay. The formally proved theorem in the donor applies to its original gate. [Earlier calibration and review](../z-diagonal-chang-20261127/REVIEW.md) · [Pinned ZF192 donor](https://github.com/jamesyc/BusyBeaver/tree/88c1fdbbddb1f9759d9a12a6345acfecfbcdcbfc)
