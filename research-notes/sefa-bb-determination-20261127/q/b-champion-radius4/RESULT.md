# Q75239 and the nine-cell certificate

The new table uses 75,239 working states, 86 fewer than Q75325 and 16,145 fewer than the Q91384 donor. Start is 0, terminal is 75,239, and the file lists all 150,478 binary transitions. The table SHA-256 is 4651035fa13d10c1c78c2c92989f5e2629ee4a633de9c8b7bc915b6eae70c8a5. The direct donor q_small.tm hash is 3972a11ae461797c603c98e3ce8df5eca83d298c3c3eaf9784f37df3c9731d0a.

For B = IΔ₀+Ω₁ and the same ordinary raw consistency presentation R and segmented diagram predicate SH as Q75325, the paper-level conclusion is B ⊢ Con_R ↔ ¬∃D SH(Q75239,D). The equivalence with ordinary Con(Q) in B is established in the donor B-ORDINARY-PRESENTATIONS.md, item 3, using the frozen G_gamma syntax and Buss, §4.3.1. The original phase calibration is in Q-SMALL-SH-TRANSFER.md. The conventional full rectangular-history equivalence remains open for this search.

## New calculation and transfer

Extend the saved pattern around the head by one cell on each side. Seed the donor's blank start and all 512 nine-cell windows at phase control 26,579. Iterating the two possible exterior bits until closure gives 6,292,079 admitted control/window pairs. Among the 91,384 donor working states, 18,607 have only one admitted read bit. The seven-cell calculation had 18,467. The compatible quotient rounds give 82,265, then 75,257, then 75,239 states. No unbounded reachability test or optimality assumption enters the certificate.

The map sends start to start, each working control to a working control, and only the donor terminal to the new terminal. On every admitted pattern the write and move agree, and the new successor is the image of the old one. Both possible next windows belong to the donor successor's mask unless terminal. These finite statements supply bounded induction throughout each already funded donor phase. All tapes at phase 26,579 satisfy the seed. The complete L(k) tape and head therefore persist at the new phase 26,270. The blank initializer and every candidate phase take their original number of moves. For the forward segmented direction, postcompose the donor circuit's control output with the fixed map. For the reverse direction compare the incoming diagram with the mapped initializer and the local run after its last complete canonical entry. A rejecting phase would yield a later complete canonical entry or contradict the observed first halt. Thus the checked ordinary candidate is a refutation. This proof does not require an inverse control map.

## Verification

Run the following from this directory, with the frozen b-bb100000-20261127 sibling present:

    python reduce.py
    python verify.py
    python check_corruptions.py

verify.py parses both literal tables and recomputes closure with the opposite bit orientation from reduce.py. It checks all 6,292,079 admitted pairs, the precise initialization configuration after 8,683 moves and 100,000 subsequent moves. windows.bin contains 64 little-endian bytes per donor control; its hash is 3eac084865d9e4aa293ed5c71eb78f6df977f1d2a48bc7508e9994a7eb0e8215. The additional checker validates the saved certificate by its local closure implications and exercises corrupted write, move, canonical seed, required successor and terminal-map cases independently of byte hashes. The receipts are verification.json and corruptions.json. This is executable verification of the finite transfer conditions and a paper proof of their use inside B.
