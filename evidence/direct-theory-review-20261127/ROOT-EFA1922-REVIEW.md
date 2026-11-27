# Coordinator review of EFA1922

The exact target is the binary-power presentation EFA1 proving that ordinary unrestricted first-order Con(EFA1) is equivalent to absence of a full literal halting history for the 1,922-state binary blank machine. This is a paper theorem, not a Lean proof. The original 61 clauses and ordinary proof translations remain unchanged; shared ordinary-proof files were byte-compared with the published EFA1988 packet.

I read the new initialization and dispatch proof, final literal-history convention, and both elementary witness bounds alongside the independent review. The leading 40-bit ROM record builds the original 23-bit goal using the existing interpreter. It is executed only at setup, before any proof selector. Every nonempty dispatch skips it before reading the selector. Thus it is never an additional axiom or selectable rule. Setup preserves the copied candidate input, and rejection clears the stale cursor before the next initialization. The independent review explicitly checks these conditions, including setup's empty scratch and nonempty pending goal.

The six literal phrases, unchanged 4,422 source operations and 61 true records generate 121 VM instructions and 7,252 ROM bits. The fixed startup takes 106,149,051 transitions plus two boot moves. The compiler's arbitrary-file invariants and positive instruction durations support the elementary full-run bound, including rejected earlier candidates and setup/skip overhead. The reverse proof expands at most t+1 instructions against a supplied t-step literal history and extracts the same ordinary refutation. No cut elimination or succinct-history substitution is introduced.

A fresh isolated replay passed build.mjs, semantic.mjs, independent.mjs and verify-corruptions.mjs. Every one of the sixty original manifest files remained byte-identical after reproduction. The literal checker replayed the entire startup, 15,488 instruction-entry windows, 237 feasible returns, 816 core windows and all 3,925 covered row equations. Coverage includes all 1,922 working images and one halt. The semantic suite covers all source records, input/field restoration, malformed candidates, ordinary proof fixtures and twenty new setup/skip tests. These finite tests bind the printed physical proof; they do not replace its universal invariants.

The complete 25-page PDF was rendered and all pages visually inspected. The unchanged ordinary-source volume is included, with historical physical counts explicitly separated from the final machine. Ordinary proof translators remain paper algorithms. Accepted at Protocol A tracked author verification with independent agent review and coordinator replay; no independent human audit or minimality claim.

Manifest SHA256: a4b9e4e176fd844c20ee66209861deb3672fb4781fec3d5680aeeaaed1fa159c.
Table SHA256: e9de5aaa6217c1b21e9153453be2c3ec2ca777e1cb9c03b1700b140bd45fc6bf.
Implementation TeX SHA256: 88445ac8fe3c074ca3bd5842a59e5ca6365239599c18c15b5ed6fee413411174.
Complete PDF SHA256: 52060cfa0d14fed6d0b681b60b99ec030ce7a5baef4a5cf1b4aac00d98adb388.
