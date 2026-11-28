# EFA1764

EFA proves that ordinary EFA is consistent exactly when this binary machine has no full blank-tape halting history. The new decoder folds a three-step return into a single step. This saves 123 working states compared with EFA1887 and preserves the original proof checker and ROM.

[Transition table](efa1764.tm) · [Transfer proof](TRANSFER.md) · [Inherited arithmetization](baseline-transfer.md) · [Full manuscript](efa1764.pdf) · [Review](REVIEW.md)

Run `node verify.mjs`, `node literal-check.mjs` and `node semantic.mjs` here. The first reproduces the winning quotient. The second checks the printed table independently of the merger. Its `--corrupt` control must fail. The working labels are 0 through 1763, with initial state 0 and halt 1764.
