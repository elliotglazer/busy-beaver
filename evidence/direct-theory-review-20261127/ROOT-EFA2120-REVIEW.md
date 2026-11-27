# Coordinator review of EFA2120

27 November 2026. I accept the new physical transfer at paper scope. The ordinary first-order EFA1 calculus and its syntactic elementary proof translations are inherited from efa9840-efa-v1.0. They appear in full in Part I of the new 24-page volume. Part II defines the final 2,120-state machine and its complete rectangular history predicate.

I read the complete corrected addendum and its independent review. The pool invariant records the skipped prefix, chosen field, unconsumed suffix, temporary reversal and stash reversal simultaneously. Two transfers restore the pool and prepend the selected field in its original order. Four phrase opcodes expand only consecutive literal pushes. Rejection clears partial work before reuse. This proves the unchanged 61-clause certificate language is realized, including ill-typed raw inputs and empty parameter lists, without treating a finite sample as a uniform proof.

The finite physical map is restricted to covered raw states. Exhaustive entry, return and live-core windows combine with the arbitrary-file shift and guard invariants to cover runtime paths. The map preserves literal steps and separates working states from halt. For reverse comparison the paper expands the unique valid raw path beyond a supplied alleged halting duration. It does not assume surjectivity of a chosen inverse map.

The forward duration is 1212785 + 2^(L+1)U(L), with U a fixed polynomial. The full-history code is bounded by 2^(20(t+2)^2). The reverse expansion uses 1212785 + 100(t+2)(7541+t+40). These and the inherited ordinary-proof translations have fixed elementary height. Bounded string and row invariants therefore suffice in EFA1. No unbounded truth predicate, arbitrary-rank cut elimination or PRA-only totality principle is substituted.

A fresh copy passed build.mjs, verify-semantics.mjs and verify-physical.mjs. All 50 source-manifest entries were unchanged afterward, including the final table, map and receipts. The replay includes 61 record expansions, all ten ordinary EFA fixtures, 34,816 entry windows, 252 feasible returns, 816 core cases, and 4,308 projected action equations. Negative controls remain active.

The final table hash is 40411067e94a80ab8884fb3d3ea31005d4af41bfa2fc4820d422beeb651547ab. The complete PDF hash is 705dbd5c0c36f256b51527aca1b7dd4ede8787ff17bd6512baba5408dd613d13. I rendered and visually inspected all 24 pages. The front matter explicitly separates historical Part I machine numbers from the final machine and history convention.

This is Protocol_A tracked author verification with independent agent review, not Lean or independent human verification. The exact old 303-state calibration is outside this result.
