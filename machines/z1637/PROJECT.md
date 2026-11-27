# Z1637, version 5.0

For the two-symbol, two-way blank-tape machine in z1637.tm, PRA proves that absence of a full literal halting history is equivalent to ordinary first-order Con(Z). Z has equality and membership, seven closed axioms including Foundation, and full Separation for arbitrary formulas with parameters. Choice and Replacement are absent. The ordinary proof list permits classical logical reasoning, modus ponens and generalization. Sections 1 and 2 and Appendix A of the manuscript specify its coding and the 46 Horn clauses.

The working labels are 0 through 1636 and 1637 is the distinct terminal label. The head starts at 0 in control 0 on a zero tape. Each step writes one bit and moves one cell. FlatHalt uses a Cantor pair of the duration and an integer packing every configuration row. The rows use an 11-bit control, a fixed-width left-offset binary head, and the entire tape rectangle in increasing coordinate order. The manuscript fixes field order and leading zeros.

The bound volume z1637.pdf contains the complete ordinary proof comparison, stack semantics, initialization, header and file argument, row projection and both PRA witness maps. All executable imports are local. SHA256SUMS.txt binds every other packet file. The supervising researcher manages the authorized private archive. No current size claim depends on optimality.

This edition follows Protocol A, edition 2, at elliotglazer/protocols commit 9d4be56ed4955ad66a82db6ed1acdbaf4f4144cb. The protocol is the archival convention. The mathematical theorem uses the elementary syntactic and computational arguments printed in the manuscript.
