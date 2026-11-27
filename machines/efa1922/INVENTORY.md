# EFA1922 inventory

- efa1922-complete.pdf and its TeX wrapper contain the entire 25-page argument, including the original ordinary-calculus proof and the new implementation.
- ordinary-proof/ and source/spec.json bind the unchanged unrestricted EFA1 calculus and its 61 clauses.
- bytecode.mjs, coding.json, program.json and rule-image.bin specify the initial goal record, 121 instructions and 7,252 ROM bits.
- backend/, loader.mjs, build.mjs, efa1922.tm and map.json bind the literal table and row projection.
- semantic.mjs, independent.mjs and verify-corruptions.mjs supply semantic fixtures, complete startup/row checks and negative controls.
- independent-review/ includes the final EFA1922 review and inherited physical/semantic reviews; FINDINGS.md and research/ preserve qualifications and experiments.
- ../../research-notes/efa1922/optimizer3/ preserves the additional author optimization artifacts.
- ../../evidence/efa1922-release-reproduction.json records the four-command isolated coordinator replay and unchanged sixty-file manifest.
- ../../evidence/efa1922-pdf-qa/ records rendering and visual inspection of all 25 pages.
- ../../evidence/direct-theory-review-20261127/ROOT-EFA1922-REVIEW.md records coordinator mathematical review.
- ../../evidence/efa1922-release-manifest.json binds the release and added evidence, excluding itself.

The original SHA256SUMS.json is retained byte for byte. The complete ordinary-proof translations are paper algorithms; the finite checks are not a replacement for their proofs.
