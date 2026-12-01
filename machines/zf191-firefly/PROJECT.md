# ZF191 audit brief

Audit the exact FireflySentinel machine at upstream commit `375beaa2ebff6ff9b7fcb45723c13831a4f6e38e`. The release includes the [mathematical argument](paper.md), the [evidence inventory](README.md), the original table and its licence, and an independent executable check.

The halting statement quantifies over finite blank histories of the two-symbol, two-sided machine starting in state 0. States 0–190 are working states. Entry into 191 halts and counts as one move. The Lean targets are the original closed-sentence representation, the two unprovability conclusions with their stated consistency and soundness hypotheses, and standard nonhalting under ordinary ZF consistency. The separate numerical target quantifies over all natural numerals and ordinary proofs in each of ZF, ZFC and predicative NBG with global choice. The outer arithmetic is EFA with ordinary consistency of the corresponding theory.

The trust boundary for the formal result includes the Lean kernel, its three stated axioms and the definitions in the challenge. The paper additionally uses the linked ordinary consistency, model and proof-printing arguments. The source repository receives credit and retains its licence. The audit and paper are released in the Busy Beaver evidence repository; the wiki cites the original construction.
