# Z1618 · ordinary Zermelo consistency in PRA

For the 1,618-state two-symbol machine z1618.tm, PRA proves that absence of a full literal halting history is equivalent to ordinary Con(Z). Z uses equality and membership, seven fixed set axioms including Foundation, and full Separation for arbitrary formulas with parameters. It omits Choice and Replacement. The manuscript specifies the Hilbert proof predicate, its ordinary open/closed-instance comparison and all 46 proof-search clauses.

Control 0 starts on a blank two-way tape with head at the origin. Working controls are 0 through 1617. Control 1618 is the separate halt. Each transition writes one bit and moves one cell. A halting witness is a Cantor pair of duration t and the packed t+1 complete rows. Each row stores the 11-bit control, left-offset binary head column and 2t+1 tape bits in coordinate order. The leading zero and field-width conventions are fixed in z1618.tex.

The complete mathematical paper is z1618.tex and z1618.pdf. It proves both primitive recursive witness maps in PRA. The attached local generator, source, ROM, table, map, tests and independent review bind its finite claims. SHA256SUMS.txt hashes every other packet file. This is a paper proof with finite replays. The archive follows Protocol A, edition 2, at elliotglazer/protocols commit 9d4be56ed4955ad66a82db6ed1acdbaf4f4144cb. Publication is managed by the project coordinator.

The release changes a single pair of children in the ROM prefix decoder relative to Z1637. The selected encoding flips 514 of 5,862 bits, preserving all 2,704 primitive opcode boundaries and all 251 unary operands.
