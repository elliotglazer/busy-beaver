# EFA1988 inventory and verification scope

- efa1988-complete.pdf and its TeX wrapper contain the complete 25-page proof. The 15-page ordinary source proof and the seven-page implementation manuscript are also separate.
- source/spec.json, ordinary-proof/ and the original SHA256SUMS.json pin the 61-clause ordinary EFA1 syntax and both elementary proof translations.
- bytecode.mjs, program.json, coding.json and rule-image.bin pin the 144-instruction VM and 6,835-bit record image.
- loader.mjs, backend/, experiment.mjs, efa1988.tm and map.json pin the binary compiler, fixed startup and partial-row projection.
- independent.mjs and verify-corruptions.mjs independently enumerate coverage and reject three row corruptions. verify-semantics.mjs exercises every record, pool operation and all ten source fixtures.
- independent-review/ contains the EFA2049 semantic review and the EFA1988 fixed-prefix review. They match the final manuscript hashes.
- FINDINGS.md preserves limitations and provenance; research/ preserves bounded optimization evidence.
- ../../research-notes/efa1988 preserves additional optimizer source and intermediate research.
- ../../evidence/efa1988-release-reproduction.json records coordinator replay of all four documented commands from an isolated copy, with all 56 manifest files unchanged.
- ../../evidence/efa1988-pdf-qa records rendering and visual review of all 25 pages.
- ../../evidence/direct-theory-review-20261127/ROOT-EFA1988-REVIEW.md records coordinator mathematical review. EFA1988-FINAL-BINDING.md pins the final independent review.
- ../../evidence/efa1988-release-manifest.json binds this release and its added evidence, excluding itself.

The original SHA256SUMS.json is copied unchanged. Added release documentation and review evidence are bound by the outer release manifest. The complete ordinary-proof translators are explicit paper algorithms; finite tests and compiler checks are not claimed to replace their proofs or to provide Lean verification.
