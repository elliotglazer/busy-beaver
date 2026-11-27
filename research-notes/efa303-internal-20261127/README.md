# EFA303 execution-bound review

27 November 2026. This checkpoint establishes, at independently reviewed paper-proof level, an EFA1-formalizable equivalence between refutations in the exact raw calculus and full written halting histories of the unchanged 303-state table. Ordinary EFA1 consistency is not yet internally calibrated to that calculus.

The author proof is [RESOURCE-BOUND.md](author/RESOURCE-BOUND.md); the independent review is [RESOURCE-REVIEW.md](independent/RESOURCE-REVIEW.md). The author's historical awaiting-review labels are preserved. The later independent review records acceptance of the resource result.

The coordinator read the concrete predicates, resource proof, independent review and logical boundary, and verified all 24 author-manifest files. The elementary majorants pay for all earlier candidates, the persistent stack, unary-register work, appended spare cells and growing tape gap. Actual bounded call/return records avoid induction over an unbounded all-input contract. A shadow stack handles the nonunique empty-stack encoding pair(0,0)=0. The final witness contains every tape row.

The independent review reproduced the author audit and checked all 606 table cases, 8,278 runtime bindings, 2,312 macro cases and 6,015 stack-alias cases. Its exact affine bound 64U+1134 is below the author's conservative 68U+1134. These finite checks bind the implementation; the all-input mathematical bounds provide the internalization argument. No Lean or independent human verification is claimed.

Two logical obligations remain. Ordinary unrestricted EFA1 refutations must be translated to raw refutations with one elementary bound, and the reverse translation needs its complete finite ordinary proof-template library. Both are being studied separately. The external model argument and general first-order cut elimination do not supply the required elementary bound. No impossibility result has been established. See [LOGICAL-BOUNDARY.md](author/LOGICAL-BOUNDARY.md).

The accepted larger [EFA1922 release](../../releases/efa1922-efa-v5.0.md) already uses ordinary EFA1 consistency and full histories. Its theorem does not use the unresolved EFA303 logical transport.

The exact EFA303 table SHA256 is 9f41472f17b4954da3750a1e027c2143e9a93ccb01280dd8d6974ff7b27f8571. All copied source and review files retain their frozen bytes and manifests. This is an additive research checkpoint, not a release of a completed ordinary-consistency theorem for EFA303.
