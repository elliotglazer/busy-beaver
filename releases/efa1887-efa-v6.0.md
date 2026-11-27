# efa1887-efa-v6.0

EFA1 proves ordinary Con(EFA1) if and only if this 1,887-state binary blank-tape machine has no full written halting history. This reduces the reviewed 1,922-state baseline by 35 states. The ordinary first-order proof system and consistency statement are unchanged.

The [literal table](../machines/efa1887/efa1887.tm) has 3,774 transitions, initial state 0 and terminal 1,887. SHA256:7811e5ddd9ae66db50d2a7544bcfb77abab0a8d0462a93ae6abb3325622814d4.

The [three-page supplement](../machines/efa1887/efa1887-supplement.pdf) and [inherited complete 25-page proof](../machines/efa1887/reviewed 1922/efa1922-complete.pdf), with their TeX sources, establish the ordinary proof translations, implementation and EFA-internal bounds. The new construction exchanges two equal-length prefix codewords, then merges compatible raw states using a checked transition map. Every reached transition preserves the tape, direction, next-state image and halting condition. The source calculus still has the same 61 clauses.

[Independent coordinator review](../evidence/direct-theory-review-20261127/ROOT-EFA1887-REVIEW.md) accepts the new paper transfer. A [fresh isolated reproduction](../evidence/efa1887-release-reproduction.json) passed all five checks, including all 106,149,059 startup moves and 3,922 covered raw rows. A separate Python checker verified the final equations, all working images and terminal separation. All 56 frozen source files remained unchanged. The three supplement pages were rendered and visually inspected; the inherited complete PDF retains its reviewed hash.

This follows [Protocol A edition 2](https://github.com/elliotglazer/protocols/blob/9d4be56ed4955ad66a82db6ed1acdbaf4f4144cb/Protocol_A.md) at conventional paper-proof level with independent agent review. It is not Lean or independent human verification. Author pending-review labels are preserved in the immutable packet and superseded by the later coordinator review. No state minimality or global record is claimed. EFA303's internal ordinary-consistency calibration remains open.

[Project target](../machines/efa1887/PROJECT.md), [inventory](../machines/efa1887/INVENTORY.md), [reproduction commands](../machines/efa1887/README.md), [all search notes](../research-notes/efa-large-20261127/SEARCH-INVENTORY.json), and [release manifest](../evidence/efa1887-release-manifest.json) are included. The alternative 1,894-state candidate is retained as research evidence. Earlier tags remain unchanged and the repository remains private.
