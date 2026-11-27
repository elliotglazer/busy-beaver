# EFA2120 findings and retained limits

1. The first shared-pool implementation gave EFA2237. Its table and build receipts remain in the parent efa-optimizer-20261127 research directory.
2. Four literal push phrases, 01, 001, 0011 and 00111, reduce the same construction to EFA2120. No raw-tree opcode or new logical rule is needed.
3. The new parser does not evaluate arithmetic terms. It reads full binary trees for clause metavariables. The unchanged grammar determines which judgments are well formed.
4. The entire parameter pool must be restored after every splice. Tests of a selected field alone are insufficient. The final proof and verifier track the skipped prefix, selected field, remaining suffix and old expected word.
5. State folding is valid only on the covered runtime rows. The integer map contains -1 for uncovered raw states; the paper was corrected to refer expressly to covered working controls. The independent review pins that corrected text.
6. A pair of transfers moves a word in its original order. A copying routine additionally restores the source. The paper was corrected to distinguish those operations.
7. The new EFA-internal bounds are proved directly with bounded arrays and finite syntax. The older PRA243 audit does not justify them. The forward bound prints every literal tape row and the reverse argument expands enough valid raw transitions to compare with an alleged folded halt.
8. The old EFA9840 source-spec hash correction remains preserved by its original release. This packet uses the exact physical CRLF hash 68c9ea5307d243d81dd75496945ecfb73a73f3da39a35e46d0b09d7ecd690eaf throughout.
9. Full ordinary-proof translators remain a paper construction rather than a complete executable Hilbert-proof printer or Lean proof. All claimed implementation tests and fixed row checks are executable.
10. During this work the default tool transport stalled. The abandoned pending draft write targets only the parent research path EFA-POOL-BOUNDS.md, outside this frozen packet. No live mutation targets a file inside this packet or any previous freeze. That old write was not restarted.
11. No publication was performed by this lane. The parent agent controls upload and release review.
