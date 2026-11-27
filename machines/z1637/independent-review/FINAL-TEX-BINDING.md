# Z1637 final manuscript binding

The final manuscript z1637.tex, SHA256 45b8b9b950ad69b5bad80cb8c4dd9eca2bf090f7f79d7878306fa46f753535f2, resolves the sole publication clarification in the earlier review. The target table is byte-identical to the independently rebuilt and replayed table, SHA256 086fbda84c54c51a160351b15499d4232c2affbcf21db77c0d9d52dfb49597ec.

I read the final source's complete new pooled implementation, dense startup, projection and witness-bound sections. Its ordinary axiom/proof and typed-calculus sections are text-identical to the frozen baseline; its full clause and concrete-serialization appendix is likewise text-identical. These equalities were checked programmatically. The fixed ROM, 95 instructions, 11 stacks, 69,379,705-step startup, 2,049 raw states, 3,354-row projection and final 1,637-state table agree with the replayed draft. The new explicit B+2+2^(L+1)U forward bound includes both boot moves. The reverse per-instruction bound 100(5874+T+42) is ample for the unchanged file contracts.

The final literal history predicate is now fixed: rows are control/head/tape; control occupies 11 bits; the left-indexed head occupies max(1,ceil(log2(2T+1))) bits; each row contains all 2T+1 tape bits in increasing coordinate order. All numeric fields are unsigned MSB-first. Rows are concatenated in increasing time order into g. The witness is the Cantor pair (T+g)(T+g+1)/2+g. Decoding recovers the fixed total width, including leading zeroes, and rejects a g outside that width. The start, final and successor checks retain the actual head-range and working-state conditions. This handles T=0 without a zero-width head field. It stores all configurations literally.

Cantor-pair inversion, finite bit slicing, and conversion between this exact row encoding and the previous ordinary flat-history conventions are primitive recursive with correctness proved by the same finite-data induction in PRA. No compressed trace or stronger metatheory is introduced.

Verdict: final manuscript accepted at the same written-proof scope as the earlier review. No open mathematical or serialization issue identified. This is not a Lean proof. The earlier review's disclosure of generic-VM authorship and its independent Z-integration scope remains applicable.

Earlier review: efa-z1637-review-20261127/REVIEW.md, SHA256 32919e54c84d280b12ba31caf81fa2de4801bd5c57ab426bc06e62246d9f8645. Its immutable 34-file manifest is 27c1c52a00740c0e7d04dd4f1e2ca0c8e02fbbbc17742f1ae9ecf14eea85c315. That directory was not edited.
