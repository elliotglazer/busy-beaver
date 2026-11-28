# EFA1732 under ordinary EFA

[Paper](EFA1732.pdf) · [Standalone TeX source](EFA1732.tex) · [Literal table](machine/efa1732.tm) · [Dependency ledger](DEPENDENCIES.md) · [Reproduction](REPRODUCE.md) · [File hashes](SHA256SUMS.txt)

Ordinary first-order EFA proves both that its consistency is equivalent to full blank nonhalting of the given 1,732-state table and that its consistency is equivalent to the absence of an ordinary EFA proof of any numeral value for the 1,732-state runtime busy beaver. Both proofs use EFA itself as metatheory. The first theorem gives transformations in both directions between ordinary refutations and literal full halting histories. The second concerns ordinary proofs of an attained maximum across all tables.

The direct checker is built from 61 clause templates, a 7,252-bit ROM and 121 VM instructions. The final change exchanges instruction addresses 51 and 52 after the parent's exchange of 25 and 26. The final 3,464-row table has SHA-256 bfcc756fe4109168dd190ba94c0afb0ce4f24b8fdb8e868ad78c177bbed2b74a. The retained paper is a syntactic proof with executable finite checks. Its state count was attained by bounded search. The paper supplies neither an optimality proof nor a serialized EFA derivation.

The complete standalone TeX includes the inherited ordinary manuscript and all 61 clause displays together with the implementation chapters. The inherited directory preserves historical sources and the original parent PDF for comparison. The machine directory binds the exact candidate and runnable checks. The complete prior search was not repeated for this paper. The winner, its immediate parent, and both selected-source fixture suites were replayed.
