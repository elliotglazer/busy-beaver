# Independent review: Z1618

Reviewer: /root/efa_champion. Date: 2026-11-27. Verdict: accepted at the stated paper-proof scope. No Lean verification is claimed. This review concerns the new prefix-code orientation and its complete composition with the previously reviewed ordinary-Z construction, including the final manuscript and exact literal table.

## Exact reviewed endpoint

- Final standalone manuscript z1618.tex: SHA-256 1c8b0681f572be32be5ad529e775d40ad8c04112473a5b17eaa5c19d6f5507bb.
- Literal z1618.tm: SHA-256 2938c8f1e30e95920f6846ec3988cdbd386d1e4a47c9a417e3ea81462975ea17.
- Map: ccc63fbb040d224288c5eb1b70834ad7764bc272776f13200ad78c9e0e20ce87.
- Complete covered-row mask: 5b81a80042e7c9ad0e4c8161b1dbf6472ac2ab5eda6ebd46a38219dd8d7fba47.
- Snapshot of 21 source inputs: INPUTS.json, SHA-256 b7c4cd8cf2df47f87d673e5035f30be15f7286a3bdd4da2402064c4031aabab5.

The target starts in control 0 on the all-zero two-way tape, has 1618 working controls, and terminal control 1618. Its two symbols are 0 and 1. The stated theorem is the PRA-internal equivalence between ordinary Con(Z) and absence of the exact complete rectangular halting history specified in the manuscript.

## Mathematical delta

I inspected the compiler diff and the complete manuscript diff against the already reviewed Z1637 manuscript, SHA-256 45b8b9b950ad69b5bad80cb8c4dd9eca2bf090f7f79d7878306fa46f753535f2. The ordinary axiom list, its typed 46-clause presentation, proof transformations and clause appendix are unchanged. This review relies on my frozen Z1637 ordinary-proof and final-binding reviews, rather than a new external consistency premise.

The only semantic source change is a permutation of two children of the Huffman tree at prefix 10. Each affected code has its third bit complemented, while its leaf and length remain fixed. The new codes for 0,1,C,P,G,E,Q are 11,0,101,1000,10010,100110,100111. Each raw unary operand after C is unchanged. There are no literal phrases. Because both execution and skip use the same oriented tree, decoding preserves each primitive operation, operand and record boundary. A cursor correspondence relates equal offsets in the old and new streams; it does not assert equality of their bit contents or physical controls. At every corresponding opcode boundary all data stacks are equal. Copying, clearing and restoring the ROM preserve the correspondence, so rejection and acceptance agree for every finite candidate. The underlying parameter-pool restoration argument is unchanged. The implementation numbers original internal nodes before performing any child swaps, giving the claimed deterministic orientation. Only six internal nodes occur, so JavaScript bitwise truncation is irrelevant here.

The orientation preserves all 46 record lengths, the 2704 primitive operations, and R=5862 ROM bits. It preserves the 95-instruction, eleven-stack abstract verifier. The recompiled physical table must still be checked separately; no old control map is transferred implicitly.

## Fresh reproduction

I copied the 21 required inputs to this independent directory, preserving their bytes and relative imports. The first snapshot attempt omitted a dynamically read rules.json; that inventory issue was corrected before the successful runs. No failed mathematical assertion occurred.

The fresh semantic replay passed 276 complete record cases, 552 malformed/truncated rejections, 252 pool restoration cases, 24 tree-parser cases, 30 reset continuations, seven ordinary-Z fixtures and the nullary toy fixture. These finite examples supplement the all-input boundary argument.

The separate signed-coordinate physical checker compared every one of the 69377315 startup transitions against the final literal table, then checked the complete installed file and arbitrary-context phase representatives: 12160 emissions, 187 feasible returns and 816 core windows. The union has 3319 covered rows, partitioned into 1842 startup/boot, 691 emission, 393 return and 393 core rows. Every marked row preserves write, move and mapped next control; all 1618 working images occur, with one halt route. The independent mask matches the pinned mask above.

My additional winner-only rebuild regenerated the dense loader, its full byte-array trajectory, the union of startup and universal body coverage, and both fold orders. It reproduced the exact table bytes, map and mask. Raw size is 2019 = 936 engine + 979 printer + 104 converter. The two quotient orders give 1623 and 1618 controls. It checked each codeword transformation and every unchanged record length directly. A deliberately corrupted literal write was rejected by the physical checker. See winner-rebuild.json. The experiment's finite search is not an optimality proof.

## Startup, histories and internal bounds

The width-eight printer writes 735 blocks, containing 5878 packed bits including the guard and padding. It takes 561563 steps. A six-zero marker is absent from the payload because its maximum zero run is five. The checked converter reaches home -5889 with 733 fixed exterior ones and the identical 5874-symbol canonical file; two explicit boot moves reach the first VM instruction. The arbitrary-file body proof tolerates this left exterior. Only this fixed complete blank trajectory is used for the loader.

The final manuscript gives each duration-T rectangle a row consisting of an 11-bit control, a max(1,ceil(log2(2T+1)))-bit left-indexed head, and all 2T+1 tape bits in increasing coordinate order. All rows are packed MSB first as g, and paired with T by (T+g)(T+g+1)/2+g. Computed widths recover leading zeros, and excess bits are rejected. The control limit and terminal are correctly changed to 1618. This is an ordinary literal deterministic history, not a compressed execution witness.

The PRA forward witness construction retains the prior primitive-recursive source and runtime bounds, substitutes B=69377315, and explicitly includes two boot moves. Reverse extraction expands at most T+1 positive-duration VM instructions on a file of at most 5874+T+1 symbols. The covered-row induction compares complete configurations with the supplied rectangle. Since covered working controls map to working controls and halting occurs only on a covered accepting edge, an actual terminal rectangle yields the corresponding source certificate and ordinary refutation. No unproved theory soundness or semantic consistency assumption is used in these syntactic implications.

## Scope and reproducibility

Commands from this directory with Node 24: node inputs/z-code-order-20261127/semantic.mjs; node inputs/z-code-order-20261127/physical.mjs; node rebuild.mjs. The final-manuscript binding is also checked by check-manuscript.py. This review is independent of the new orientation's author; I did author parts of the earlier shared EFA/pooled implementation, which are not represented as independently authored here. I found no correction needed in this final Z1618 delta or its exact endpoint. PDF typography is outside this review.
