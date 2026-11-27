# Reduction notes and findings

- R01: copied the shared header architecture from the Z lane, adapted only import paths, flat-tree spec input, toy format and the EFA block width 16. The ordinary proof VM and ROM did not change.
- R02: carried operation groups yielded 3546 states (1722 body plus 1824 loader). Decoded groups yielded 3179 (1355 plus 1824). All common-core, glue, graft, startup and finite corruption controls passed.
- R03: complete valid-row coverage on the raw 3276-state loaded engine contains 5565 rows. Forward/reverse folding yielded 2779/2781 states. The selected literal table and map satisfy every retained equation; one covered raw edge maps to halt. Full-table bisimulation and reachability retain all 2779 states.
- R04: the 2779 paper preserves the EFA-internal claim through explicit polynomial physical costs and a fixed-exponential flat-history encoding. This is not a transfer from a PRA theorem merely because the same code is reused.
- R05: the copied HEADER-PROOF and PARTIAL-PROOF notes originally had Z-specific example counts. They are now labeled donor references; actual EFA figures and theorem appear only in the EFA-specific manuscript.
- R06: all five EFA2779 PDF pages were visually checked. No Lean or full executable ordinary-Hilbert proof printer is claimed. Independent source/coverage review remains separate from the author's proof.
- R07: the earlier EFA9840 hash-binding correction is recorded in the frozen baseline F17. Reduced papers pin the corrected physical spec and corrected baseline TeX, not the prior LF-canonical digest.
- R08: the Z agent independently reconstructed all 5,565 covered rows using a separate literal bounded-window simulator, without cover/foldPartial. Disjoint contributions were 3,196 startup/boot, 1,256 emission, 678 return and 435 core rows. It also checked full final masks and exact installed tape; no fault was found in the EFA reverse bound. The immutable reviewer record is retained separately.
